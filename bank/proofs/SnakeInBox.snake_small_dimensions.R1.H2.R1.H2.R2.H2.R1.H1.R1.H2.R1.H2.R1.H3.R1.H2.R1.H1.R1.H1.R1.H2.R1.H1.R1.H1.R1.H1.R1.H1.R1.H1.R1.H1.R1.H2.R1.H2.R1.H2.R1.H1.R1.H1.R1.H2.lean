import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(48,false,true),(51,false,false),(12,true,true),(0,false,true),(3,false,false),(13,true,false),(35,true,false),(31,false,true),(11,false,true),(31,true,true),(25,false,true),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(48,false,false),(51,false,false),(12,true,true),(0,false,true),(3,false,false),(13,true,false),(35,true,false),(31,false,true),(11,false,true),(31,true,true),(25,false,true),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (48 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R0


namespace Packed32Bank.R1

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
  (∀ z ∈ ([(37,true,true),(48,false,true),(51,false,false),(12,true,true),(0,false,true),(3,false,false),(13,true,false),(35,true,false),(31,false,true),(11,false,true),(31,true,true),(25,false,true),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(37,true,false),(48,false,true),(51,false,false),(12,true,true),(0,false,true),(3,false,false),(13,true,false),(35,true,false),(31,false,true),(11,false,true),(31,true,true),(25,false,true),(47,true,true),(42,true,true),(42,false,false),(7,true,true),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed32Bank.R0.H1 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ (s i == s 0) = true
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed32Bank.R1

namespace Packed32Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 469803011)) (.fork (leaf 4496334851) (.fork (leaf 2348867587) (leaf 2348900355)))) (.fork (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 13087318147) (leaf 9329238147)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927))))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39035280089091))) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022725570691) (leaf 91818818592899))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 79791760605869319544422404) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 1155085)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 42334217707533))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311)))))) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 113811198828687)))) (.fork (.fork (leaf 9346855575561) (.fork (leaf 44531361898505) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 29138736029701) (leaf 46730922074117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 47830836387863)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199)))) (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 100615582834823) (.fork (leaf 122713866717090412655427718) (leaf 1253401)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 154) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (.fork (leaf 10671579275) (leaf 12550627475))) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293649) (.fork (leaf 106113677910169) (leaf 106113677893785))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))))) (.fork (.fork (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 1368103) (leaf 30239724216359))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 1384489)) (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128154696997159993552978084) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 33538124898317) (leaf 33538124849165))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 130304812884139) (.fork (leaf 130304812884133) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (leaf 25841409253391) (.fork (leaf 61026049810471) (leaf 34637770711055))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097))))) (.fork (.fork (.fork (leaf 35737416605737) (leaf 35737416605713)) (.fork (leaf 35737416572945) (.fork (leaf 106114751783081) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766697) (.fork (leaf 132504104607917) (leaf 132504104607913))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996881045) (leaf 134702859460773)))) (.fork (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424633258023))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 105015642841239) (leaf 105015642742935))) (.fork (leaf 135802505322663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 66524816023607)))) (.fork (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 106115288604825) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 68723839311925)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))))) (.fork (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 1613893))) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 56630687948871) (leaf 56630687883271)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))))) (.fork (.fork (.fork (leaf 1679437) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306960662733))) (.fork (leaf 130306155323533) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))))) (.fork (.fork (.fork (.fork (leaf 61028197523471) (leaf 100949364644900102929432590)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 53331750395921))) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 51132995624981) (leaf 64327135158341)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134704470204565) (leaf 141453323896930263275028676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 65426915254295)))) (.fork (.fork (leaf 65426781003799) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 1777753)) (.fork (leaf 53332287348821) (.fork (leaf 66526963769431) (leaf 53332287348761)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345)))))) (.fork (.fork (.fork (.fork (leaf 142662397308512430458568904) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153)))) (.fork (.fork (leaf 70925010329693) (.fork (leaf 70925010280529) (leaf 106390194929471084095537232))) (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7181459523)))))) (.fork (.fork (.fork (.fork (leaf 7181459491) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 65427854876711) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 66527500754985) (leaf 66527500738601)))) (.fork (.fork (leaf 108807751488355205487820872) (.fork (leaf 108807456308923179341512744) (leaf 1925227))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))))) (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 68726792429645)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))) (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091597))))) (.fork (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788))) (.fork (leaf 1957999) (.fork (leaf 69826438291503) (leaf 69826438094895)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 110620845065368920025317422) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 112434676557187077582389300)))))) (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 140204444672231) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950812216))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8255266907))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003))))) (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))))) (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243728991))))) (.fork (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824383) (.fork (leaf 2105473) (leaf 70927023611969))) (.fork (leaf 70926889394241) (.fork (leaf 70926620958785) (leaf 141304358969537)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358904001) (leaf 141304224751809)) (.fork (leaf 141304224686273) (.fork (leaf 141303956250817) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4243733) (leaf 4276501)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4276503)) (.fork (leaf 4227353) (.fork (leaf 4276505) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4210975) (leaf 4260127))))) (.fork (.fork (.fork (leaf 4227365) (.fork (leaf 4276517) (leaf 4210983))) (.fork (leaf 4227369) (.fork (leaf 4276521) (leaf 4210987)))) (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991))) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4276535)) (.fork (leaf 4243773) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4276549) (leaf 4276551))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4276585) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4276597) (.fork (leaf 4227449) (leaf 4276601)))) (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4440485) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4407743) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825))) (.fork (leaf 4407755) (.fork (leaf 4506059) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4522457))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775)))))) (.fork (.fork (.fork (.fork (leaf 4489695) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4424177))) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4407799))))) (.fork (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4440573)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))))) (.fork (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131))) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543928876) (leaf 11678146606)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476)))) (.fork (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))) (.fork (leaf 1794195) (.fork (leaf 876563) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))))) (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 116559507521576) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 11275231272)) (.fork (leaf 16308830248) (.fork (leaf 136350717116456) (leaf 95669054717996)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 13087637548))) (.fork (leaf 109962706092076) (.fork (leaf 11543470124) (leaf 14698250284))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 131952938975276)) (.fork (leaf 136350985551916) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 14698266670) (leaf 11677818926))) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 12214296630))))) (.fork (.fork (.fork (leaf 12550848566) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 116560447045686) (leaf 12214558774)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 131953610063926) (.fork (leaf 16308944950) (leaf 548923)))))) (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923))) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))) (.fork (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187))) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))))) (.fork (.fork (.fork (leaf 16107724912) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422649416)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))))) (.fork (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))))) (.fork (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 113) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 9060786307)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 13087334531)) (.fork (leaf 10939949187) (.fork (leaf 1089541) (leaf 20341569134595)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 90719172731011))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 22541666230281) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 81000834017453136196747268) (leaf 112710479093893))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 81605370723245044522893318) (leaf 96217938911367))) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 120294539230241169366663302)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 44531361898509)) (.fork (leaf 44533509398543) (.fork (leaf 44531361882121) (leaf 44533509398541)))) (.fork (.fork (leaf 44533509398537) (.fork (leaf 83418980840616371656237074) (leaf 117110136283269))) (.fork (leaf 30238650327047) (.fork (leaf 119307280507029) (leaf 119309428007063))))) (.fork (.fork (.fork (leaf 119307817394325) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987)))) (.fork (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 14698373275)))))) (.fork (.fork (.fork (.fork (leaf 121506840682651) (leaf 86322065875085)) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 88521357615247) (.fork (leaf 122606352326811) (leaf 122606218076303))) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1351717))))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414894044227608610)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 100617059360903) (leaf 127005875364007))) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 22542605918217)) (.fork (leaf 31338833174537) (.fork (leaf 57728185999399) (leaf 57727112241161)))) (.fork (.fork (leaf 31338833158153) (.fork (leaf 57728185999397) (leaf 57727112224777))) (.fork (leaf 57727649128457) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))))) (.fork (.fork (.fork (leaf 97318121824421) (leaf 128152926073696271925018760)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 59927477723179)))) (.fork (.fork (leaf 59926403964941) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 61027123585067) (.fork (leaf 61026049810447) (leaf 131403384971431)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 35737416622121)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607889) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 33538661720085) (.fork (leaf 93091568025198314593337364) (leaf 99517816152213))) (.fork (leaf 134702322573461) (.fork (leaf 65425170161703) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 100617327796375) (.fork (leaf 135801968418983) (leaf 135801968418967))) (.fork (leaf 135801968320663) (.fork (leaf 132386453901671256282251430) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953443865) (leaf 138001260044443))) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 96114251522628260181950494)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953559225) (leaf 124808194449539)))) (.fork (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 1630279)) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 119310502125765)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793800333)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (leaf 131406606491851) (.fork (leaf 131405532717199) (leaf 131406606491847))))) (.fork (.fork (.fork (leaf 131405532684431) (.fork (leaf 139639123456720932223631502) (leaf 53331750412305))) (.fork (leaf 114912858317001) (.fork (leaf 51132995625029) (leaf 64327672045651)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 134705007239381) (leaf 121510599237781))) (.fork (leaf 134705007206549) (.fork (leaf 52232641470535) (leaf 65427317907539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65426781003847) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053652125)))) (.fork (.fork (leaf 70925010329681) (.fork (leaf 70925010313297) (leaf 6913040483))) (.fork (leaf 6913024067) (.fork (leaf 7718396003) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 61029808365639)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 56631493189671))) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 68726792429613)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016382146554406048989228) (leaf 139104127590605)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 110621361578709332567834702) (leaf 140203773452495))) (.fork (leaf 131407143362735) (.fork (leaf 141303419363565) (leaf 132507192107185))))) (.fork (.fork (.fork (leaf 67627683438675) (.fork (leaf 138005018599635) (leaf 66528306044981))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104664461493) (leaf 134705544077493)))) (.fork (.fork (leaf 151125025727869210456785108) (.fork (leaf 69827109511223) (leaf 66528440279095))) (.fork (leaf 69826975162455) (.fork (leaf 113039213253971786519593014) (leaf 140204310323383))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393857718)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 66528440393785) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 136905775554777) (.fork (leaf 8523849851) (leaf 8389615675))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 17114816731)) (.fork (leaf 16846315755) (.fork (leaf 68727732084797) (leaf 141304224768245)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 141304358985975) (leaf 141304358985967))) (.fork (leaf 140204578824415) (.fork (leaf 154147487882384119948886206) (leaf 4309251)))))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4309253)) (.fork (leaf 4260103) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4292877) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227349) (.fork (leaf 4260119) (leaf 4342041))))) (.fork (.fork (.fork (leaf 4292895) (leaf 4325663)) (.fork (leaf 4342047) (.fork (leaf 4243749) (leaf 4260135)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4309289) (leaf 4292907))) (.fork (leaf 4309291) (.fork (leaf 4292909) (leaf 4292911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309295) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4243765) (leaf 4260151)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4292925) (leaf 4211007))) (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4325717) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (.fork (leaf 4243811) (leaf 4243813))) (.fork (leaf 4260201) (.fork (leaf 4227437) (leaf 4292973)))))) (.fork (.fork (.fork (.fork (leaf 4260207) (leaf 4292975)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4260217) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4260223) (leaf 4292991))))) (.fork (.fork (.fork (leaf 4325759) (.fork (leaf 4358527) (leaf 4505987))) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4505989) (.fork (leaf 4456839) (leaf 4473223))) (.fork (leaf 4505991) (.fork (leaf 4424077) (leaf 4440461)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4505997) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4522395) (leaf 4489629)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631))) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4440491)) (.fork (leaf 4506027) (.fork (leaf 4489645) (leaf 4555181)))) (.fork (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4473269))) (.fork (leaf 4522421) (.fork (leaf 4555189) (leaf 4522423)))))) (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4522433)) (.fork (leaf 4407751) (.fork (leaf 4424141) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (.fork (leaf 4538829) (leaf 4506063))) (.fork (leaf 4473301) (.fork (leaf 4538837) (leaf 4489693))))) (.fork (.fork (.fork (leaf 4456927) (.fork (leaf 4506083) (leaf 4424165))) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4506085)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4506087))) (.fork (leaf 4506097) (.fork (leaf 4424181) (leaf 4440565))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522485) (leaf 4424189)) (.fork (leaf 4522493) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 548875) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 286739) (leaf 13690830867))))) (.fork (.fork (.fork (leaf 13691412556) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 100066832859176) (leaf 112161460944936)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 112161729380396) (leaf 116559775957036))) (.fork (leaf 15771992108) (.fork (leaf 16308863020) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 112161863598126)) (.fork (leaf 116559910174766) (.fork (leaf 15772008494) (leaf 16308879406)))) (.fork (.fork (leaf 12214362166) (.fork (leaf 112162400469046) (leaf 136351656640566))) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (.fork (leaf 112163608428616) (leaf 116561923440716))) (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 226))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 9 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨extraU0, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 15, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), (sz.lift (by decide) (m.bitC 1 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 49 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed32Bank.Shared0


namespace Packed32Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x574097500ba879d039d606741a75053a013ae1c740c75023a043ac00e83f6a0fb407b5e1bb40bb501da0edac1b680b6a19b409b5c03683d6a0eb406b586ad02ad40568396be0cb404b5045a802d07cd60f3407350d9a059ae03341d35069a029ac1268026a1e340e35e06341a35051a011ac3868186a04340835c00683faa0fd407d586f502f5407a83babf06ea02ea8675413a803ab0f6a076a81b506b57056a016a87350335604d408d5006a0faaf07aa03aa86d502d5603541d5506aa02aae095401550f2a072ac0ca834aa0a540255f0e2a062a81150215600541f9507ca03cae1b940b9501ca0ecac1b280b2a09940195e1e940e95034a0d4ac1528052a1c940c95c0928112a00941f1583c501c543628162bf80c5074541a2a051409158045078541c280c2b8685028540428382b060a020a82050005787f903f940fc837cb05f201f287790379702f20cf28279007961ee40ee503720d72f82b900b9439c819cb02720472803907d9707b203b286d902d9603641d6506b202b2f04b200b287990399606641a6505320132e1c640c6502320432c00c83f4a0fa407a5f86e902e94074a1da40da58169066941348034b87a903a940d48354b0552015287290329781290229401483e4b0792039286c902c9701920e92834901496092401250f120712f8189068941448044b0e12061281090209700120fe283f101f161bc40bc501e20ee2f06e202e286710271601c41ec507620362e1ac40ac501620e62c1988098a08c400c5fe1f440f4503a286d102d1603441d4506a202a2e094401450f220722c0c88348a0a440245e1c440c4502220422c00883f0a0f840785c3708170a03841d858361016141308030be1e840e8503420d42c1508050a1c840c85c0908110a00841f0583c101c143608160bc06083a0a0d0405058241004143c081c0b8181068141408040b0e020602810102017e00041ff907fc81fe06fe60bf803f90efc06fce05f819f904fc00fcc3df01df206f81af9e0af802f90e7c067cc09f011f200f81f79c1ef00ef21b780b7980de075e41af00af3e097801790f3c073cc0cf034f20a780279c38f018f204780879801e07ee41f700f73c3770177203b81db9836e016e433701373806e07ae41d700d730d5c055c80ae072e7f065c025c822e401703e73079c039c86ce02ce7019c0e9c834e014e6093801390f1c071cf031c0d1c828e008e61c380c39021c041ce00381fd907ec03ecc37b017b203d81dd9f06ec02ec86760276601d81ed9076c036ce1ad80ad9016c0e6cc19b009b208d800d9e1f580f5903ac0dacc16b006b21d580d59c0ab012b201581e5983960196434b014b3f012c0e2c8316408b010b3002c0fcc83e601e670dcc05cc80e6076660d98059904cc00ccf0f4c074c81a606a660a9802990e4c064ce04980899004c0f8cc1e300e321b180b19f018c0e8c834601466091801190f0c070ce06181a19050c010cc3830183204180819e00181fe907f403f4c37d017d203e81de9c1bd00bd219e809e9807a07ba41dd00dd3fe1ae80ae90174873a033a604e808e900740fb4e0f6807690db405b4c06d03ad20d680569e096801690f340734c0cd034d20a680269c38d018d204680869801a07ea41f500f53e1ba80ba901d4876a036a605a819a904d400d4e1ea80ea903540d54c155005521ca80ca9e04a808a900540f94c1e500e521b280b29c06503a520d280529824a004a43c501c53f03140d14828a40450385306140214820a000a70fe407e481f206f260bc803c90ee406e4f02e40ce48272007261ec80ec903640d64e0ac802c90e640664c0990119200c81f49f07a403a486d202d2603481d4906a402a4e094801490f240724c0c9034920a480249e1c480c4902240424c00903f120f880789c3710171203881d8983620162413100313f87a203a240d121a880a8980a207224191009138222002243e101e1303840d8482c200c278742034240a10121300840f048382018270d0405048082070260c08040904040004f87fc03fc40fe037e305f801f8877c037c702f80cf8827c007c61ef00ef103780d78f05780178873c033c604f008f100780fb8e0f7007710db805b8c06e03ae20d700571f825c005c43ce20e700671869c029c404e038e3831c011c410e000e30fd807d881ec06ec782ec00ec43b601b6302d80cd8826c006c70f58075881ac06ac60ab002b10e580658f812c022c401603e630798039886cc02cc701980e98834c014c6093001310f180718f03180d18828c008c61c300c3102180418e00301fd107e803e8c37a017a203d01dd1fe0dd005d10ce88274007461ed00ed103680d68e0ad002d10e680668c09a011a200d01f51e0f5007510da805a8c06a03aa20d500551c12a002a21e500e5181940694414a004a3e1c500c5102280428c00a03f220f900791c3720172203901d9183640164413200323c3d201d2206901a9182a400a443920192381240224401203e230788038886c402c47e03101d11068881440244601101e1107080308e1a100a1101080e08c1820082208100011e1fe00fe103f00df0c17c007c21de00de1c0bc033c209e001e187b803b840dc035c3e0ae002e10e700670c09c011c200e01f61c1ec00ec21b600b6180d8075841ac00ac3c12c002c21e600e6181980698414c004c387180318408c010c300300fd083e801e87f0dd005d080e843b401b4302d004d0806807a870750035086a802a8602a01ca106500250f0450005087c803c8607201b2105900190e1d200d2102900490c02403c420e200621f0d1005108088070860c20042104100010e1fc00fc103e00de0c178007821dc00dc1e05c019c104e000e0c3d801d8206c01ac1c158005821cc00cc181300230401803e83f07a003a086d04168006830ea006a081500250700a00f208390019061a400a4101200e20f062002208210001061f800f8103c00dc0e0b8003810ec006c0c0b00130201801e81f0740034086a002a0602801c8106400240e088000810f800780c0e0036020b000301e1d000d0102800480c02003c020e000601c3400140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf3054883a441bc20c610640482a63fc60cc50562830526e530c29042e49ca610520c809d94c2dc472520c5104668333414ae0a371438835c272530ccd1f144a4a62fea2f489894c7fd4561121299d148204a7c530813046688324117e3a298bfa8e0a440a22e91120885f8c5d82354106214e0a6146a2be1079a82c6c18f608fb04038321c1c8e0f1b042d83e1c12e22ec115c08e504188539c985088204477622ec890e4c2bcc18e60baa9764c20041ee60991073088402559308010575827ac1366087307b983ecc1522099104088e122419317f515a48bd26116a0f35076a830d41eb92b4985dd831ec14360f1b060d8296c10b6394993188b5c252930bbb063d8286c1e360c4707c38da824c93080104058282c1366087307b983ecc1d22244986308e1261cc20c809424cabc450e23f889024c92041f0d3f8995388b5c25f130d3d07ae4de261d560dab04d9821cc10161ff305d88222413e135898fff825ac19d6097d06714c626127a0f5c90c4cca243fc53e89848d830ea5d130a1b05bd4da266ea22509050c4ea2617c20f3904c84ca261b5a3e709144c22d47c6209d505204d22610ea08c1066a4e2261776087b050d82c6c188e0c871f404dc261636087a9384c2d0c73020d429584c2b541169330987ae83aa414813d098ff1838cc12660a129284c22a41e52290987ae83ba4148121099ba88286419d20ca90520498261b9a36f09d04c200413220e9105a08248419012c09848e87f8c193a0a9d05094a02616da09f09804c306c1a36089b050d82c6c19360f0707238241c7d0123f19000829027be328e106864b7c6142209f09af8c35b462e125f18bfa8fa0273e309b304398202c43e30cf306d58bbc675e20a1c9b78c226c62022af09d78c93c41d212af1860d8346c14360b1b04c38391c6d4124f18544827c271e331a11cd84a3c61c0e38311078c2c6c12b6342097b8c286c130e0be293b8c296c12b60a1b058d8366c1a362d7186b883f4414812571850d8296a72e3096d07368c5c63fc60bad1f38c27c41426090b073982faa74e30bad05094a9c650e209711318832c414b634c1050d8261c6d41287186cd8316c14360c9b06238211c6d4127b187558eec613662bb18405827c267630ca9050c48ec63fea09d506068204c15da3d209cd8cf2c41d2a3421052d8256c1ab60a1b058d8326c1e0e0e0706a38fa027963383119988c2c414360d9b1458c20c41ae130b1860d829041fa20d71042d83c6c18f62fa1068f4ccc644620a1b052d898c410b60f1b063d8f8c41a3d313187c9884c615a60a129f18c3cd4116a0e351750498c616e2097106b8832c45e81223186cd82eec12e20da1079a8347a70630b7106038381c120e0a1b058d8326c1b36095b044d825c41ae20dd107e88d7461c120cb105204e74619b60f071e684c746180e0907050d8326c1b360cdb044d835c4143222d186e08290279a30b4306a18dd4414320a3d05de83d7261a30d9b066d825c41342375186dc830624ea30aa907ae4ed463fc61fff0724826b475c23ce1070e826ac17660b2b06b583434172617fc9728c286c16360d9b05dd8256c1e6a342106d0825c258a30f35045a8350c16860dbd061e83d7240a30f0706438286c16360c1b052d83e6c10f6249091c8c301c1c0e0907050d82c6c19360d9b05dd8256c113624909748c311c1c8e0d47050d82c6c19360d9b05dd8346c1ab62491845a8290468423be09848c286c1e0d20918ff1838cc12660d33050983d7c15d60eeb04d982ecc1a560cab15088211c19360c5b04b8835c414620d510726837b416192a118bf182f8c1b8609a30686837b41499241184c383e1c108e0a1b078d8326c18360c7b062d89a0277c30bc106b84af861f36087b11f0c25c41b420f3496f0c3c1c190e0a1b058d8301c188e0b8717604fb861b5a2ee184f883db4142526e18524827c275c309ad05f08387449c20bb49e70c26b41c3a0db51270cd604135538e184d982baa51c30b2b05d9826aa41c30b7105e8827444c413761858d8256a4ec30f4d1e508de8458420ccd07af8347c2fea3e6104238948419363e411c404f98644c23e4104b88366c14360c0706238da8244c320a112308e28450420c429230c301c120e0a1b064d8366c11362e2097d0c2754116937a1874a8d08414b6095b06ad8286c16360c9b07838381c1a8e3e8118d0c5fd41a3d21a184c98348c1eb92ea1876a83d726d4308130bf182f8c164608a31150c850413253ca18559833341ebd34a1850d8296c684138a18bf182f8c11463d409050c3c1c190e0a1b058d8306c14b60f9b05208d08444413d2187468363412a6086c9290c261c108e0a1b064d8306c18b62e219110829026c4309a504f8498861c120a4104ad82c6c1a35222186b883f44584308cd078f4d08616e2094906a483822504308130bf182f8c72820e53041e8264c1eba0c47072383ef414360b1b05dd8346c119a0a41068f83c7c13aa0b349760cdd04102536c1840983c1c190e0a1b058d8301c188e0b8716a04d30616e20c4706a38286c19360d9b06ad8a1025e830dd107044dd0617c62b411da0c2f4c13252b418bf182f8c1a463d4184de83d725a8317e31aa0ce5041ca609929ca0c5f8c17c6083d10a0c398c1eb93e4185b8832c41b4208cd068f83c7c1e6a0bbb063d8286c1e360a5b042d8a1061c120dd106b8481063fc608ab0575829344f030e6d05094ee06164a099295c0c2bb415420cb106d0833b41de9358185d9830aa4b03098307ae4e6061026080305018d4024303096d04f84fa061686288106a14da0615620e089340c29041ae20bc1045a4ca061d8209c106b8822d410b62481878d831ea71030c5b04b84a2061306081307ae87ff4170609929b80c2e0c140609929d80c360c1eb92b01840982d0c1a860c0307018d4061eba0e8304c94e4061e5208a91c004c406193609069080c320413e20fb31b00c21cc14152601840983ccc196609929900c286418320f29045483da411d2380187ae8a006148209071000c326c1135) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1b058d83c1c1c0e3b0106a14ed564d4a260095aac3aac1b5609b3043983acc10161ff3040083ec417620f51114a4f956107a0f5c972ac20041d560bab04d9831cc1d66080b0579826441d220de107088304413e20eb70437832025f2b0a8b07358e5941cfa1fe895cac21741cfa086b04d9839aa5b2b08010ff18284c454a0aeb05f58320413660e7307b98242c4bca0e90954ac200416a222958640838c413e12c95848e8b3943fd1249585d68294a712b0b71128a82e34181a0c31057d8dd841c1127158623897c2762b0801048e8232464292315848e85fa417d209dd06944945610260b53072982a32622b082306128294a7c2b08b904c74b85611720e369b0ac3eac1ce60aca9d0ac3a4418223e64990ac2004123a0f4905f4838da682b099307ae8a0141c8d2815850d8306a602b08a504c94805619360d469ff2c39c4192a0c709bf2cfde4525127e584008264418420a9099f2c290c47cb0e0304c94f79611d20f5c96f2c34145dca0d9a92f2c7f8413e139e5850d828ea53cb17f518f2cfde451e22f489f72c336c5dcb0a1b079d4db9610020c8104b083acc13660b729172ceec415153ce584d98202a59cb396512724d396604a3f649272c29f410b938e585fe8289410b130e585e083f0413f13f659224820025ecb0801063082fa476cb0d2107484ad9618360d1b050d82c6c1b36095b1a10825c272cb091d0ff4832f417d1216584f58f4227ccb080104c883a441bc20e1110804a99614360c069932c3874143a09f107b68e9c268cb099110e48287270cb09910748837844af1206584d982bac7a112fa584218f4e26f4b098905d28284a774b0b7106c483e24172923a59e84838727b4b0813045182c8c6a0125a5840985f8c17c638a1059182f4c1c0e09931352c2c6c1c8d3aa584058342c49f209f09152c3acc1f6609b3043982d2c13d624449452c301c1db636889052c281c120e091b064d838ec1136232505204cc966e120c869192c28e41d4208389692ca314724a09e71dfc4e4967c4a0b67176c88fe2424b09b305a54f89616e2250504c085fc4678a20251438825c457b236a104c38286c1d3609b09412c3204604b09b3075948096180e0a0717e2c286c12360d9b04cd826c412e133c5840988b147d8a0c07050d8261c2fc60be305918871612c609929f62ca1c451612ec585758ab2413660de107b9895e41d2122c586238391c14360b1b04c38381c777128c5874a8e11416ce09e719a24bd161432375113a2c2ba44ea13b4585098e3841d5533459aa288d16180e0a1b04c388fe26a8b30d911fc8261c14360c4712f88269a7c8b0fa90652820941f920be91522c2a2c1d1609b3043982bac119624459e8483052708b08131dfc8bb6468420a5b04ad8356c14360b1b064d83c1c1c0e0d471b5082bf41dfa0a429cc2c7ffc13fe08e70bf782dfc5db22a85128289c1468412a85840983654166608b304c98311c1c8e0d47050d82c6c19360d9b068d8356c7291270584ad8356c16360c9b0703889627a0b0c0718e88286c61a125059c188a122720b0b7104b8835c41d620ab106e889dc41c11260586cd8216c14360f1b060d8276c6ea20a191202c33a415d233089402c2c6c1c0d300587a2835141c9d3ff985b88204c138a0bc51fb44efe610260ac3176c85f8a47f30aa30bf14f7e611060dd3062683dd24bf309b906dc8243a53f30cdb044d8842243f30eb304058342c10020be106f08320413e20b6d04d2826241e4238f8927cc2db4131138f984c583e2c51b130f987d4832942ff13f7985dd8d284569137798640821a41db13b79850e82db45af13379853e8a6a246f3091b05cd4f5e616360c8696bcc38746be20a1c92bcc20041422081110804c5e616e2081319dc822b4155a30990666825fc5f720be30bf18e28411460f5d07de85fd45e9208f5174482eea5f730f87078d831ec52513bb985f18c7642fc533b99c5c8d3a44b7208cd0666822fa4b730f6314dc4e6e6119a0b6e94dcc2334174e0a571d5c4fae61ae20971076883ac414813ab99f148d08414b60d5b050d8326c1e0e0d4712f84e2e65a720ccd1f9c8247a417338a106a14fce65252087b063d82c6c1e360c8707c38e2847a7317f506a14b4e67c720bbb14a48286c54b20a5b12cc8b1627c730b711f6c82e04130217f1066682f9c50e230d912f88311c57b20a1b07388261c17c617e30451832341eba0fbd059a4af66188e0a47050d8246c130e099b05f185f8c136231d984518358c1eb93ed98bfa8ed625db3098704238286c19360c1b052d8316c68423948966cc2dc418a20a5107384e36616620988946cc38641db130d987838321c14360b1b062382e1c6d413b599f18822d41e6a0ed504ea83d741b7a0d4307838321c14360b1b060d8311c170e0a411b508a966199a0a36992cc2334174d225986a38da8278b30fd111d84b16668422b489a2cc2dc412720ab904dc836e41d2a0995068a8225473320c09050482334174e17f517a48a5244b330ccd05f34e66616e208131974828b4115a0aad04338255c16ee08ef054f83afc18fe091306c782b3c185e0e49104c4c266119a0a3e904cc3ad41bea0be115648f42448d217f5046683334147e097f190c83bb466d217e117a482eec18f60a1b078d82dec1f0e38a1057a4c866123a1fe31ce48992475520a91060e83dcc175a3ea904d9827c414260d0b04358206c13120a3107c6825c41ba60b9b07cd82c0c1e06091b058d82174160e0c87046e8340c188532e985b88204c76520bc512744d3a6119a0f6e9274c2334199a0f6f1fb48247a41d30cb5043a4fda6154608310bf182be476d30d87048d82cea66d3091d0ff182a441ee608f304d982ecc1f160bcb0435830ac196a0bb5043a82f7417fa085d0509831a41e0609d307ec491a612223aa90548899241ee609b306858206c50121fe3060e82eb47d5209f105098262411060f8d06e94a6a618fa085c98d4c7f8c144a3e709f54c26941b4a31709b54c23cc17660b8a9d54c20041d560bab04d9831cc1d66) (ReplayFast.packedGroup 6 0x2a8386fc82d8a65073751050c832a417420a409a41c204c7a06388386038381c14360b1b07838261c1c8e270386a182d0c2fc60be31181c394c76813d03917e8286c188e36031c81c2e1c1f0e0b1b078d8321c18f62c509b01c5f8c17c62ec11dfe8cc941a85220399fe88bf414360a5b06238d08443fa17e305f18c7547eda3bfc9bfec20b467fa2dfc9dfec22d451fa0f3499fec301c1c0e2e5111c84b7f645fa0a1b052d8311c684232fd10fec3e1c108e2411078d8326c18f60c5b11f04cbf641fa0812917ec2eec130e08b5079a85f8c17c628fd871e83ef41eb920fd8bf182f8c19460f23115049df61026096306b18868266fb1fff05068b1f411ce09d70bf782efc1bfe0dcd04a289824154617e304c383e1c14360f1b0603831ec45112c7d943e829bc153e249d07af4a1f65d7a08c504778387c1b9a3ebc9bdecb2b41a860b4312d2827f4130e0a1b06038311c56020d4f05f08cd346d5208589f5ec3d1471392ebd9c5e827bc1d7e201d067f4aaf6100217e90ff4829a414520c809a5ec350c7d5a0b429c5ec9cf41b22089704ab830dc1b9a373d87a28b4924e7b245d1e1e82f9c1bce091f04bf828dc141e0bff115282f3463ca0d451fb28393a5c7b080104308d1724c7b0c1b044d8286c193609071ce84f0f610260dcd18ee8219c14ce0b5705bb831fc12263c5d11528350c16860f451aee8286c52ba3f6506c74d77618360c071c5088124451131dd84008c3741ac20f61047083d1c1a4e0ce71e2e8f42415d60eeb04d982ecc1b16084b1cf64c37610263fed079382a5c136e0c1f068988a9478ba0f451aae8fd941e1d355d86a182d0c6a3a295d866d82eec1a0e0a19060c8c4a41e6a0a3d05de82e8472020d029e2ec3c1c502a2cec9a2ec29841901245d85b888a7418a209510ff88202417e20a3706e682514573b081305768b2b41a860b4312d28261c1b0e0a1b048d8301c188e09fb0bfd89c247b4a098d05a9821b2453b391d060f831fc17fe249d86e68ec72713b2cad06a189694130e0f87050d83c6c180e39ac9d8ec2514595a0d4304a289694130e351d850d8301c4f59391d85b88f42415d60eeb04f582fac13660bb30439839cc1ee60cab04958242c101a3ded06048282417ce201d86e68ffb6128a2cad1bf6c350c4b4a0987050d8301c188e3e809ef6c200441da0b6107b08224273db081306a182d0c160609fd05ec8acb4184e0fc707c18380c180628d504c94b3b61e0e0c87050d82c6c180e087b1144483b61c8a376c9fb6c21ec7af20b429bb6c27c4775a396d06038286c130e356d06e688fe26adb091f05e68a3c272db226d048f8b9b4179a388911444b9b618360d1b050d82c6c1e0e0e471f40489b61b9a27ad06438b2b416360b8705f18eee413460b2f0598825b4129927ad96d68350a775b097f06e68a6b41a86234516d6ce2841f0e0f1b1cd6c31ec5e9129ad864382c6c170e23f89f56c380c1806320c9b56c280c1006320c9d56c3064555b0a191956c32a4155229089e56c95c41c112cad9b608c3645bc220f49c56c24741f523e4505f482ee413ba1ff9079e82172765b0dcd11624acb610020b610470821627a5b091d0575827ac136608730545831ac505a17e90ff48309c18d237289d16c7fa418520801048e87fa42fd208290634821a46f99282d87d983a2c18d61fe906148ef326f9b314d042e49f361f0608389de6c2474529a085c99e6c3b8c13c60fc316e6c2e8c142535cd848e83aac489a0daa94e6c2b64112131cd8ff183a24174a3b45040e4db3646f20b3a9366c36b461ea09f1160482e9451193ccd848e87f8c1dc609e3061183f0c10ba086b0635826cc10e60eab04f5884c41039334d86fa8ea22469b08d105864f5364302081c96a6c306c14360f0705a14e536131209f094a6cb9341001314d8535832041ce60a729726c7fa42fd2082904b483202549b091d057787fbc41520b4b04658913613660873043583a2c19d6085d0bf483af41dc5278d848e87f8c1c5a092d065f83efc103a085d153a83aaa731b091d0fff8ae52631b084b06ec486361b660fb305d9821cc10960a0b04f882844134a0fd89e46c202c1f1609f104d28284417b1288d8ff182bac10360dd305094bc3610023b0d048e49c363ffe2f949d86c31541caa086f064f881027a1b0843061c4b43611b20f989a86c31941325250d970a8ec52721b081305768254c1f59210d8715822ac101a094c9b06c391c16362be117484a83657c220509906c204c170609831a0a4b036196208709a06c221c7d1209589c06c20041f623ff505a0832427feb0bb10584827c26feb09b304398202c57eb0dab19fac8604143923f594fa8286c10760f0706ac83c54148529f585b88296c188e0e09130083c9414860d591f448221a65eb0fb1193a82b4279eb0e1d187a8287269eb091d0ff18230c19860ae2987ac36b47e6920f586038381c14360b1b07838391c4c02094299bac3cec1f0a08849ebac24c413e12d75848e83e7c1abe085c9cbac306c17b60a3b05208346446492e7585ed828ec1a320a389d3ac980417292a7584d9821aa64eb0fb1154a82ec278eb08eb1a5a833aa68eb1fe304d6838741d560dab04d9821cc15d60ceb07718278c1b460fc3050948ed612e23eb91b404b6d64c023e809adacd2241b6925b5853682f54149929b586038241c14360c9b14fc4bad618360d1b044d8286c16360c9b07838391c120e2b009a5ac26cc10e60dab070e82874175a3f358ff18202c15d62ee0939ac980410863ed505214ccd63fc6086b0635826cc10e60eab04f58b8d2526b09b3043982bac1b562e35870e82874175a27809d1ac387472e20a1c991ac26cc10e60f7307558282c5de1243586038381c14360b1b055d8256c5fab342105ca4df56196a0eab04d982f2a57ab1fe30435831ac1366087307558282c13d6326494eac3d142fc531d5840983d145a813ed585b88204c1c060993073282e541e4a0a59070483444147134d58666820fa49ab39e507834e3565caa3b78946ac311c1c8e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x201b987a8d1927fd7091d0ff182fa43fd2396506b48217415ba0edd16d98337c111a30f506d68284c13e20ba50508826226dd708b104b682c24143a0bab063982bcc1d212ceb848e8b14c592a0ee30bf4824a45ee520eb84008fcac1902203307d5839cc1596356b041f8a5ac166227b09ab5cb14c592a09291ae64a5ae123a0f451cd582ee461f2082f1935824a458e6085c9935c24743fd23965042e82b741dba306b0552827c260d71fe3040983054100a0fc506318284c1b260c5304c9822341cca0cdf07e68ff2a7357091d0fff828a47c560be91cb283ea410ba0add073c829e416ca0c2505fc827c47e6a288d05a68e36416ea0a829f95c247414d20be90bf48277410ba08bd079e83cc4169a33b304f8494ae10020c8105a0827c412da34649f15c24743fd217e9155e838a465952a2b84ac8319447c9222b87418378c19460f5c9a15c200413220e9104f08f14a605708cd16928337a7f97243516e58da84188e0d47050d8326c15760d5b17ea4b72e130e0b8712e5c286c16360a5b075d8bf5243970a1115d84fb2e1ee60af304d9831cc15d60ccb12224cb2e14e60e690739829ac10b934cb93e68264a49970e0904e88cbca51970c19050c823a41ed2330897a5c5f8c17c6087d18c44ed2e1ee60af304d9831cc15d60bab171a4d52e7516214b17458892c6fd9314b9ffc8b49242970edf1e2e8350c6bba0a1b05dd8a92e116a09d51af94892e16e2081306e282f1416260d6f174589eb41a860c0705038286c12360bbb04c3822ec1d0e08b5079a82f8c13aa0dbd052082e841b42248a9f45c210c1a852e8b96568b3b41add268b843e82d8a75170c1b044d8286c19360f0704c38241c4171248b868282d8a71170b7107288fda261170b71040983cb4195a0aa3131949c2e19b20f989d85ca73417d12b0b86ea8246c1b75230b855185f8c76d20ef89a85c3d145aa5250b908582eac18e60af315054842e6c160df51762880ca6c17080b04d983dcc54170df51c324c82e175620329105c37d457e53c0b8635833ac47e5340b852d8256c1ab60a1b058d8326c1e0e0e0706a38b6d24fe70d1b1daa8c02257e73c7515ea88fce58a609e29ef9c346c76aa2eb49af9c3cd452520a3514004a7ce4c420b7098f9c35c46d9a08f89f79c31ac58a6282c9b79c21c4140a0af89d79c35e41bc52af39ce18204a65e70b25079182be279e70c8716da4b3ce16e20b950582834946d0128f385598378a61e70e85108483eba7ee7227304094bdce1d7a085c9bb9c2dc410260a150432831941c120a5b06ad8286c19360d3b06a3833e41e4609929f39cf3941d552e739d3987f8a6ce7080b06858e53274e70e6d04b68f9c264e70f2306f1489ce11660b3304c94b1ce1cd20a630602491ce1fa60ef49c39cd08410e12873858d83f6c1a3120738ff1827b41b5a37a504f849ece13e20c8907848328267670a890444832827b6709d305094b6ce16e20fcd0551820c46de217e304c38361c108e0a1b048d8326c14b60cfb059d827ec18b63421053882ac41d620e090606829041a4a30e506c649cce1e8a0de29d99c35d419692b338bf18d10c17c52333875983ecc136608730755827ac1c3a3bd3050e484ce10d609b307558cfd26c672f7119ba498ce2fc6098d06c38246c13f52233855a82bd278670eb307d9826cc10e60f7305058b7c41d2120338ff18f42464c92fd386358af544fa7087310b24ef4e7dc21fe295e9c7f8c1c5a092d0ff64f74e3fc60ef1046283314158a0ec5059383c5c192e0eb70437823bc15de0eef0ff78207c1d6a3f929669c2004123a0b4b07a58232c13660bb3043983e2c17160e8b18d18d68c1902398d04348e04a5aa7082d1a414d54e1a662c53060a8849410d53153869983054169608cb04d9821cc10d60e8b06758d14c59293c5384088320258a73379048e4d14e123a2a4d0fee8278a50a70cb505da4c14e182a3615070e4fe4e1bea2293064285f941b0a0e1f05598f78c12de082d1d49826b41c3a0bab063982bcc2fea334d06a7826e469053a93969282dba55270e91069085fa24527096f048e8804c1ee608f3067982bcc13660bb30439831cc1f16086b05c583a2c19960c150519834cc1c3e3de304a285fd450260a0d04168d08c157209b905e78353c17c235a31d168366410ba0de91c09c2cf413b1281385b7837345a49201399a6826441d220d4f0770837842fc209b90bfa8d78a7bc70f4d1b9e8e6e26bc72ee307a68e6e4199a0e1f055983d146f792ee3927183acc13660b4b060a828cc1a66337d070f820b4684524e38400832041042081105e78210c4cc60a33054a836544c020c1505238251c6c1a0acb048d83c6c179a0e7307bd825ec16de0fab1f514998e10262eb517d2829041e0e0887050d8246c1cf60b7b06038311c18760ab5067a82bd4186a0f5d0601826a447ea0d5904768c0526b47091d061487fa419ba0b9898d1c20a413c20d989f51c2004156a09ad06fa87fb413220e910636837842fc20c81057a8204410860bce9851c384413e120a393918e7427e47082d045f82ffc77852723850d89c5276470f0706438286c16360c0715114b48e7aea0bb09a91c8c5418520be89c91c278418b129239111898f473a20a1b062389c24190e0b1b1511c3b6c64472aad1ba84888e180e0a1b07838908a68470e4514114908e1a8636ad05a14a08e5a8608bf070f8379c186e0bff067f8ef0e7a120aeb05f5826cc1ce60f7307558242c498539c386a18dc04168531c39c418204a43870a031da04fb0e16860f0706438b78414360b1b107a8311c170e32fc9661c264413c22d949261c26b41bea3af10ff64c30e1836089b16a68286c19360f0704c38241c1a8617e31c2182f8a5a870b7104098d20c138a0dc505e283c9c152e0b1314218e40c748717e305f18eff410f60b1b06438d10e1a860b431c21c26f47ca9284386038281c120e0a1b048d8326c1a760bbb04c3822ec1d0e089b045a83cd417c60fbd154182cbc4d060a4105d0836841a09268387e082f4411f1) (ReplayFast.packedGroup 6 0x3a7785b88211447693277840082bac13d60beb04d9821cc1ce60f7307d98242c1d2209911ceb827c24f6f0f8705f14eede681a0b4295dbc311417c6277d0bf14f6de10260a3b06238d32a4b6f17f51aa54e6de10023af104f8830743fc2282507554dade669a2a0b04a74eade154609450bf14cade15c622b7856e83b8a796f0a1d0755826cc421924b79da587f8a716f2ec71a5e4a2de3fc60b6d06b68f9c27e6f0df51efd4bcde123a1fe305d183e8c14260bc3042e48cde2fe62b070ff94b4de17762a651c44494de172a081304fc823e41d46350d07dc4b8de101630a31d52498de3fc60e1d189882872646f1fff06fb838dc586f2ba713004d0de161e08b91ee94e0de66d20c1c941bc326c108d3037858f8215c3fbe0edf156b820fc156631d70719824cc11ca09e51f65837d45a7539d78ff083784190131d786fa8adec55f635571d448233c59ae337a956bc34cc1bea0ccd17f34f35e13a208f8966bc311c14360f071a5e4e35e159a2d22946bc26ac1b56378915aa82ecc10e63e87077987fcc680d3357848e827746b46313b05f44d55e13ea17f51acb4e55e622a0c7505a08234242af0d9b077d82fec1ae2342106a48252412b629f3058d82bec78b13457841889e5c64460c1b068d8286c16360d9b04ad8b65a4f2f0cdb04ed8286c1e360a5b042d8b65e68420d709acbc2c7c592d25978703883c47a092997866d83b6c13b60a1b058d83c6c180e0c47064383e1c5d8231d505214b25e5e2e2afb1efd829dc602e2fd313838dc5a7e2f34751e664bc5e157238069b8bc2004123a0c771a53826441d223a891c0382a3c1bc208cf19bd8210c19020c4707238bd941a420a1b058d85fa41e0e0e0704ee8290c10ba0c0317c44a05e10fa3272980bc26541566083f17f3cbf4c7bf63c751383831dc774e34a704398e69c151d35e7878f837d453cd39e7878f8a79e448e0eab04d988b9c51ce096d15d849b9e1ee60b4b13868aa9c112122e78ff182bac5b9a2f0c9a73c37d455f60e909c73c3f0c5ce528e786d683f0c7be2081c9fb3c2fa41db20c99044c8fb2c11212b679285837d4480e094e9eb3c364419ae0fd712858245a72cf334d06fa8abea62cf2347152389a9c774e08731cd34999e1b360a1b11338301c50e1226784668295a78cf0d951b068980268cf0fd71bfe4919e66fa3f231a114a19e157209b9048e87f8c1efa0cfd16a349e9e67fa21289dd3c282c43e12ba786238391c14360b1b066d8cd1a6b4f097f18e3822fa734f0d851b2d4a69e116e2fa5126a8f4327d4f0d45040c4ba9e17762087043d49a9e11d639f106754aa9e13320c149953cdfec4a8e3e7311234b29e13a238729a53c277c1a3e0a4506b783b7c5a4d20a7851f83f346a952f278421828e449aa0d429d93c3dcc15e609b3063982eac79e92d27906385f7c1002091d1563838041d3a0c771c6a85fd460122afb07488af1c688e3a35043983aac1b96092b0555826cc106a080d04058ebc413e20b0907264af1e135a0e1d0755826cc101609f1050883cdc76462fa498e3c2f347ef233fd14944bb1e1e0e0c87050d82c6c51492ac784008abec1d22099106f0832043fc22e3b04f84a31e17ea29229863cec8c484520c793008311c1c8e0a1b058d8336c1a36334787038c88a468f086b191a831aa5a8f0ecf1723828ba4a8f09f1040083a4413221fe104f0832025c8f3c331a1583dcc13663c8c9523c2a2c73e20e8a9123c3874143a0dad17394d11e14162bf49223c3ecc6c0223329423c2ca411f1304785b88204c164a0d2504c98382419a60d0904f8886241016090b04d9839cc630d3987840982f4c44553187875582fac47493e8784058242c13660e73075582fac7a120a1c9143c9a2c51e53c878521828f41cb20d029243c2494165209589443c261c170e2087850d82c6c188e0c87157949c1e15160e8b1583c26cc10e6080b0575836ac40653507866d830624a0f0e6507c18c41a520f2a65066d4c41e72ea309105214f81e1c0e287310524d81e10260a1515154e81e1c6609330472827942fca3ecb16614d01e701a32f49203cabec75113807863b8277c105e2afb1c324ffee1db60b1b1e794dfee1ee60af304d9831cc10160bab19fa4f7ee1d660fb304d9821cc1d560a0b04f5880ca43f70a43071c8300c7bc936fb87328210c67c93afb869c8a82a55f70f730579826cc18e6080b05758c82a49f708cd066f4e3ee1ee60af304d9831cc7e6a0bab060e4ddee1bfa0e2305294edee1f4625b495bdc3d344275337b9b9d83454112a0ab904dc820bc119e3c331a1583dcc11e60cf30579826cc1766087306398202c17960a2b05758206c18563ef305d58f424107e3bbb05128d8847d953bbb8ff18204c14260cd306d28264c13e23f3507918342414220a1d060e8d9cc1e9a0ead1efc85f8c196a0d87048d827ec168e08d304fe82f84135a0fb5066f82d547129373b86d8894ec1c6609330472827947a773ecb169dc26441bc22d94929dcf8ec1e9a213b1a6a4c4ee1eb20918909dc3d1460553e3b9d1d8b8ee101609b307558e8d274773c3b04d983dcc1d562ef09e1dc20041d660d7306f98342c19160c4b0725822ac10d60b6b0575887c410e609f3044583a2c14960f2b07b5833ac6cb6083f07a28a56c4a560c0117ad8387417560c7305798e8241002091d1f8d821745eca0c2907148ed9446292f5b840088604143a09f1066882eac1a620e0d06398393415e60b2107484a56e100220eb04578cc6c58b60c809b2dc247458a62c951e0583b8c2fd21fdd17b94b16e1002091d0ff18c66c17d21fe91cb283c841a4208a1042e82b741dba2db3066f8223443020dad05a68284c1da6367298cdc2004123a2181050e82eac18e60af3184d8b26c10ba09dd15494b26e123a096907ea85fa41e7a0b4c984dc200412420e909f8dc247412d20fd50bf483cf443020b4c998dc200410260c011675820fc6dd63feb066083d0412520a2904148233c5b660925066f8806c111a0dc304918364c13260c6504b18b72c4e65)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83f0bf2920841572092f06fa8cd3417c23277128582bcc48d20c7305d585fd47392383704d68d69a90430df50bfa9008468163420a010ccd3455f60f4d18bb887dc62f177c18fff82fdc15660e0ea3e0c204c4e1e74410764827241b920bc904e38205c176e08f704fb8303c1b020e0f053b839141566082d396083854162a0e951a108b72ca2820e5b06ad82f8c12360c9b071d8351c132627cd04b19a904156d72c185b88204cf882664125a083454157208b738809bd041c127241052d8356c14360c9b069d8261c1a8e0cf905f197d061e4621c4b7a0c3424d8820ab7065283ea413e2080b04d982a2c7f9d4b4185b88204cfc820a1b052d8311c1c120d09362082adca28209931edb8334c116e31a938808329454dd5141859283c8c5b9629d4bf20c366c1576098706b882e5416f217e2b320cddcc156e724105329a906116e71011de75c90616e20e09052d8bf141cb57c4184e88349463e56c4185588b79412e17441b64082a9c172e0e6f04cf8217c16be0e81062e8237c163e0f450559820b4669a0801048e83dcc11e60cf304d982ecc10e60eb306b98202c1316086b057582e2c1d16282d1e84966047d96335711ef8b5d2b3030b710ff18204c1f8a0a2504f88284c1a120cd33e408261c1b0e0a1b048d8296c188e08db059d8382413260da904e883c8c13f17c819d5b8ca7c113d6c81b08082f9c123e0aff051b85ffc107e0e452f808cd347d9609e5051285fd4653e35a6af80c2d941002091d34808cd341ee608f30679826cc176608730759835cc1016098b043582e2c1d16282d19ab8246410ba31a3065e822f44bbd690184d28d6bc669971018472827946add610187a282acc72fe0a6705ab826fc14fe0edf04168d5fc147e257f1f4f8cd341ee608f3067982bcc13660bb30439831cc1ae6080b04c583e2c10d60aeb05c587fac1d16282d05d589ffc15720c2f1b108ea7a4fff0801048e8ea7c16ca3357042e8e594197a0f3d059e822f44d9a08290640820842fea1fe318618290417a228ff048c837d417c238e51ed98307251ff1fe306d28204414260dd9065082a6414620a5307388370c18b6283714ea4d5fe1062308a92bfc37d4740d397f85b88b17c18120b6704f38269c105a2d8f1f4f8b6fc11ca09e51e848e81c17da2a45057583bac13d609f504d982ecc10e6246706c58212c505a0ab91e978289a5b7f39df19a682004123a1fe307b9823cc19e60af304d982ecc10e60c7306b98202c1a16098b07c58312c1c96086b05758206c17160e8b14168332c6fbe0c150512827c414263f35181f8eb7c1422382f1c568385413120ba90634821a41bd20e2705188d8cc731a0c8104d18337413c2270b06e94c0fe144e17f51fefcfb0c6d822fa49befc2004123a0b6519ab8217447bf3965065e822f4105225df93d98320273bf0e95055c8289c75be09a51ad788b944b5e3a2c9d6fca9bc144a30df126f826cc151638ef1d164937e1002080b07c588c7a61bf0801048e83dcc11e60cf304d982ecc10e6080b07c58fcd412e60e8b1416827c4705e0a110634821a41bd236731cc68320414620edd04f0885dc15812c5f85b88204c6e5e0dc505e2837bc143e0d6f04168ffe41ede3c9f07e782ae4733e08e516cfccd341bea08cd1d934e67e4d3e3a0705f6827d450453e9f8759826cc1ee6334c934fccd34753f3ecb05128ca7e135a0df51c7d4f27e10020b591eb78279416ca0a251c8f82a2c1d1609b3043983acc10160f8b067988c7e13e20a110448827841d3237789c8fce8b4423e0df51e194847e1002091d137783dcc11e609b305d98202c1a160f8b06258392c10d63f3504b9827c4705e38ad050882ea418d2086906f482cbc1312398d0640828c41dba09e10560834141aa20f3b050d8366c1ce126ef84008e3bc1366080b07c5827c4705e0a1104348d0ba71df0801048e8362c7f9e0c690434837a4731a0c81066e827845a1a08909eb7ce9bc11ca356f9e848a914454a0aeb07758f4b413660bb306c58212c7a5d3a6f9c378a9be182a2a45115282d2c745a09b307c5898ba70df09a506d28862469d238af1d168b6bc1d660fb304d9821cc1d560a0b1ea64b6be4b5e35af9dd883dca4b5f0801048e8d2bc1902081104348224417d20c29064c827c4731a0c0b059e82ecc631934af841482784761538af854583a2c136608730405836ac7a99372f9d2787f7c1bbe08571ca783d345c5d3d2f840082474705e0c690434837a4731a0c81066e8e48a5c5f3037055c8ad9a4c5f0801060a8e0bc7d962cd3043482364685f0c8104f082242705f08011fb382fa4102227289fe7cdd3c17d20811061489b9a779f080107d4832944d9e0c01040883cc47d9e09b3078582a2c6a4626e69f67c312c1c960bb90bfc49b3e1002374f04d983acc18960e4b064082ee410521ff9187c82fa418c60b3118d48a9126e9f0801048e82a2c745a0be90614820a4731a0c81059e88632729f0df519a68cdec55f60c47050d8261c756e24fa9d27c20b4751e3c4f041b8aa3a789f0b711b878314414a22d8f053882c541d2a388b052b8f63c11ca09e51d0382fb413ea24669ec7c37d47d1d2d8f86cd8316c14360c9b06038311c108e32fc9f47ccd3444ce3b269b47cfda41a2a2b9c9d47c5fd47eed2a8f85b88204c158629d504c38211c14360c9b060d8296c18b63421167b4bc3e2fea20f69b87c5fd46ff9270f8fff827fc11ce09d705fb85fbc14be0bbf05bf837fc17be094504168e83c7fee37fd04fa8e81a741f0b7106ca8fdcc188e0e4706a38286c16360c9b06cd8346c1ab62cf69ffbc7ffc6ffa09f51cc2834fc119a2447195348fde1c2a0b15074a8d084486a2dcb06ad8805465f921f785b88301c1c0e0907050d82c6c19360d9b04ad8226c59ef097106b88274417a235d0947bc20b47eed30f78416887f241ef0ab31a854fdde10260afd077e82b5c15fe0ab307a28310c1e0e0c87050d82c6c14b6342115064c5de152a3c6690bbc354414e13e7785598dcf25cef3df314788fde44511) (ReplayFast.packedGroup 6 0x36e5051082622fa130e3304998239413ca1fe51e9d5542682125908b284c3a9414254509b07082d3af21309eb3b48564261dbe0d6f042b8337c1e8a0fcd1692504263fbe5c09049c826e41b720d1f063b8277c12de0adf075383e5c2fbe0a8f0467983847eca08cd1f9b570268d220f4d076f8347c1ade085704d3831dc13be096f056f83a9c1f2e17df3b2883d14f5a208cf079c9794410266de135b8898f49de261f128f88301c140e0a1b048d8336c1e0e098707438dd441a860b4305de830cc13260e5313998241416c551f19ffd8eab2c3e324351ce88286c14b634212a9853bc610267cf106038286c19b60f0704c3828641a860b4307a98264c17a63af2be78c204c73a20a1b0543983c413263aad076d8276c16360f1b064383e1c730e0d42b078c204c1c260d5307a982d0c190e0b1b076d82e1c6ea20a19120288a1ad6e309f5157d98ec4cf227e71050a82c941026099307c1925c4f2e228cb06548f81af2e30cdb050d832a472e94971850c8336c14362e750bf09cf42fce308133d388264c1cca243514658336c4b960edabd38c2dc494e26271050c529c616e250711465989c619b60adb076d8286c12360b1b052d824ec16760ebb1a1082e541f4a0a6507dc8932aa0e30c0705038381c486a0a1b048d82c6c14ca0d9b066d8266c12b6375107b49fb4414820dc11c3958ec616e2081304179e2c4180e0a0707038241c1436091b058d8326c1b360b5b066d82aec1a0e0f0704c383a1c12b6089b1ba88286468426cb105ca910c41f12086504b28e1cc1326281705b183de41bc56cb185b88349412f20ca907048b034148178b184099acc4ce620c1b050d8336c1a0e0f07050c8a31c77020813070982e0c790d67319d568336c14360a5b18235acc6a7a20a1b060d82a6c14b6093b05438d084ea62453106435d4c6f262553185ca83aec8a630b1b37485e4c616e208131d5682b6c1db609db048d82c6c1e360f5b059d82c1c1d76085b07c3910c410ca09651dd2831241f7209931c3982f441e460a411399833e416c632ad07de83e8288630b71040983824afa20e130419830cc1bc60a43041e8340c14ea0e7504e882422afa3081304c98364c5ce63e8704f882844e7a30be1054854f4616e20d9b066d82aec130e3751050c8eab41c360d1b048d82c6c1336095b1a1082e54dda20df116539fb4613420e0504d85bb4616e208130704825941326281713a85eb46fca26e5105479654468427cd10623925441c8d7cd1849293344143654d0a668c336c16520a18aa68c2dc418360bdb049d832ec180e0b191b4482b6c1db6091b058d830ec16760ebb064382e549aa20df139a8831941f7209d114235cd461026099306b28380c6c0e0a430454896029aa30b7104098382412ca099307018921ab2a30a5b04ad9254614360b1b066d8346c1c0e3688bf28d8944bca30a8f3728cfd941bea7610bb28da64413ea3dfb157d90844168a3afb2b48820bc119e625199008336c1db60a1b058d8296c14760c07062383aec190e48511a109de4290a30b710409828541e4a08a507048264c1f060d1110fd5de46102636fb05ca59e4618360e1b044d8286c12360c9b066d8261c1d0e09071ba88286411d20b6907ae828f4127a0ea9128382d8c4e656991b8c8837d48421719185a2837d4ec22569104678f7cc716d6e91876d8eab29d23094104685da467a123446ab48c3ce4740e34a6a348c2b7c1bea17df07cb83d14b1224910a948c336c1db609db050d82c6c1e360c07064383e1c5665649185b887fc410127f10ac48c3b7c1ade7f1104d394246532e3751358882862fe232cd914cb8366c18b63751050c8286c19360c0704238bd2ad623259717a58261c108e0a1b064d8306c14b60c5b1a10835c4b3c20970b288c2d34157a0c82bc88c34ac19562dcb150852446cc2208cd07538347c12de0a8f063b8277c7eca761187d989f4c488d6611b508835bc10ae0edf15bd5a8461a3e09df06b783a9c686e421185478269c18ee08b92a0885f94606d54119d9383a44882309913c08c26b41bc20e1d1f398e6dae0230a131bbd82172c0230b7116c7887dcfbc20d7135f08274417a23aad05208336c19623cacb5f0c306c1a360a1b058d8261c1c8e32fcbef0c8fdc12e15de194788d15adbc30c4707238286c16360cdb068d8381c755959e184d088b42d3c30cdb05dd88bf414320c19045a83cd4120e0fc105d088fc2edc33bfd05f155b8614322745060c51b861026093505dd821ec18f60a1b058d83c6c188e0c8707c389c0ad9c30987050d8296ca9c33421187b5938665060f34a270c2dc418120bc70416836e4690570e19f7283c12a1c3224b07b75838613d240e1843c83914a6c20ec905e48383cef820a77041691f042fca736116cf825dae6c30831118554d8610261fff20909a5841aba0f1304498279c106e09ff055987f7c105a2a8eb4b0d45844e1d496184168e83ae2c31fff05ef5458615660be12530827d42fea0b1f076f835bc740e09912d3083d346ff55a61842b8c0ac55f54a61a6d091184163e0edf06ef835bc98c20f4d1cb353186105e0ab91f618db047d154461841691f04150a63a1203097e847ff234e91cb3501866afe30991cb357e869f420b671fbb53e8616e273a11bfe8338415c20a27071382ae41f4a2f26b9d0c245c15723fdeb1d0c25541aaa0e6f04cf8217cf6414da185ac966841ade082d1ffc8d3a456cd59a184099068412ba0c9305b38a3dc1bbd41a185b891284de420841050499a84105a09a6b350c269c8f820a8507139728456ce7ca104c38286c180e3458be50ceadc64b15ca198e18fb0c6d82250b12f88ecb464b144a185b88310418a20e5104a88202417e25f211b478899c7acd5f2184168215ade43652104aa83554133e7b212390c20b4163d7b21840991f04163e0a85049a83cbc17760c7b050d83c6c188e0f8705f197d042fc56521a49083b7c105a357f184c8ad9a924337fd15b383d34629624faa090c7ffc11be097f05f3837fc123e0aff051b85ffc8f82)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xea707cb8f7ecf6726b38a39cc26b4da717b39845c8fd9462cd6b39b00c820fa96730bcd173b5cce678ea2bf31d1a83b8c1d5638e1179b5b4e61c3a0eab06d5826cc10e6086b06758b14c7e2d69398755836ac136608730435904e619d62c530771578e61b0a4e38b71cd80641bcd4e39845c82a441ee60cf30579826cc10e60c73043582bac19d63c0b05d58b14cb873263707715b0e61ec679592eac9a56486b2515905a483b2413920dc905638271c2fce081706db821dc1eee0ef7040782a0414ba6ee9072495364f9b20819049b822e4fbb22ea718945f76612ee4959059b9e0a4510e2ea71fb285f8c17c608b50759836cc1f66761106e19ad6416aa09b305d9821cc1e220b1b069582c2c141609eb07cd825c41ae20a3106a8881cc11197cd9876d8276c16360f1b35ac89edaa9b30df51efd99d64126e0819056d8276c1bb62797048d83c6c19360dbb07c3829ec2fc65959045a59d6611723f6512859156469cd6b5984098321c1c8e0d4310e182d0a86b3095506aa91b82bab30e49300c83b241792555984669cd8412ed45598bf08a69af2b317f534ac56566191a0dd4b4acc29dca2b1495984928240c776d5159872498062c2b31fff300c8297cdcb15e59865c8a32adcb30f451cc2539663ffe0d3f07a29e26488b20e15058a8d0845b962435052d8286c19b608cd0fff9f1a4109e08b905ef97a6445f944598fff9b6641172084f079c834e4139e0e2f2dcc8c80412e20cdb04ed99a6414360f1b062383e1c65f95b9986cd8216c18b60a1b078d8326c180e09db04239f1a2db331fff046693a641b36085b062d8286c1e360c9b06038276c108e449938b093464bd3309f53b0892a629d330971314c9d844d531669986038c744143609a11a835aa66e5324a999fb29a8a2e5331fff30088213ac5331fff04fa82f7c67fa22fd050d9446415420da1358c51266f8d2084ebc4cc3a5416e221f716c7835c412e209d105e89af8414820cb107048296c1ab60a1b064d8261c1a8e32fcb58cc204c16f61ffb06038311c43fa0be31760891cc57014d1986cd8216c18b60a1b078d8326c180e0c7b04239db84d0d1511985b88306c1d360a5b073d82dec180e0c4705209a1a4a9c2328118ea8bb04576e0be31dfe83eec18f6091b078d835ec2ff6085b06b8825c417820ed104d88e43410920b8904ba888cac0330ab32a7483e5412aa0d5504538265c1f6e0c6f073783a7c133e0f9f042f8357c16be0df53f74824e413720db907a78323cf0523f65239082c7c166a0c7b078d83e1c756e089f04669d842fdd35ce90bfa82c7addd30813070a82c5468422dcb052d8356c17c617e3050d8326c1e0e0d4705a188c0c1a855ce984a282c7c105a46e0ba74c2ce4f05154e98409943a419260a9305b39c3a4105a0ddeb874cea3c1bbd50e9aa84931a4145a086705338255c16ae0b77047782a7c1d7e0c7f053f83d14105a516932b48fcdcbad208b926b4575a6aad23f6526b4c363c2fea6c68aab4da8a484d16569849c826e41b720acf06c798384e2d33f371fb2545a6a4d2093904dc836e415720acf06c7830bcc1c23f650759826cc1ee60be106fa8e72415215269a13482834613142698bfa8829af8d30a1917a583062d8d30b453744531a61026506905618224c13ce08370bfa9a1a61e8a082d36708a752a0d35fa906c88231c112e68a8afd4c2004f3520d6105b083d8419e20af107a38349c1cce0ce707a2820b47cee41c906d38371c1bea08cd045c82a441ee62065125b5e6a6b9520c6706ab835dc19de0c9f07a2820b47cee41c906fa830fc131e08cd15e983aac175609b3063983acc15e63f6519a68333c13722f0eae54d52a4118a0b27064b9a722a95348a9076387f9c136e68a8ac54c2ac441c168a987a28dc3a9153091d2c149aca4133a0d67066b827bc1e8a082d20e482e3c117217f5107b837d450cd6b29a89483d14f2927d290787836e4e8917d29a69483b9c86920c4ea694d54a412724048aa94da224d252082d20e48f9dc1d1d6929841690724111e5a28a894c27a411727c29079382a5c14de0c1f228483d14105a09b92114968a6119a6a2986fa8c9dc69ce2afb1e8491042845325b707b75f0a65e1e089504dc9aa242fea34671bfe8365cf9117829878c98382b0530df5040082474cb920855062a829541caa0ca706cb829bc1b3e0e5f078e83d14105a2d2513b083c7c76a23d09104882bac1dd60e15058a83a5413660bb33c88597269d920ee707eb8307cd3930f45041685fd444060e9513d3507261b725090bf64c20041c826988b764c37541a694ec9bd64822e41e7246c8b364cfcdc5c7946c987a291122f5935b491fb2820b4128a0b71366487fc419ae2cd913338f7ead9937f49074a9a3242fea78c91ffc83dbaf19327a71f1282e9ad1930a0d27a4903241ace32591efd503262fea27a6bfa4d5d24141a7f8927a4c27bc69d23dfaaba4c5fd461863483079394382b6935d4906b38335c13de0b8f05a290d261b72082d284857526ea922e3d05668f7eaea930f453f24820b4d2927949850b836e4a0916949a0a483a541b720f0f1f1283a3a829374493fc45f926100209ad04668abecbf12444905f089f946dca0d4136248f42415d60deb04d9831cc10560fcb14295b1261c3a37d51d705d1261e4e0f0f041696622889325f92824820b4ff120f272cc483c3aa0930a170416992428093082d3fc4c5fd469055f898400824743ffe49891dbc83aac1366080b0685828ac11560b6b38c483784162221f904f88db9416da0e210510826241eea0ba53288566262fea6e88b4c4c3504176949898bf292222e3130eab05d5826cc18e6080b057996c22dd13529118619ea241f0e0f1b063d99382f51369e115328e90ad5130ec706538319c1ace0ee720708209af91360e1070b57226139a3dfb171e9f424135a09cd070e8f7ec55f628d6b444c5fd489c1488984998239413ca1fe51e848fb2c1dd60beb05d9839cc1616090b2d848a2dcd6115b09985182a42d613080105888378413e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8930573820dcac495f15bb0a831041e8e0ad7042b8f7ec466e2afb1d1a96de41d5609ab04d982ecc10160d0b05e5830acedca0c8506f283d94170a0e85058b9845459b20bcd27728295ac22b0d9b042d8286c1e360c0704ed8bd12ec2b0813350a8257419260a9304b395892d42b47e504aa83554114e0e6f04cf82c7c7bf62afb1d1a83aac135609b305d98202c1a160bcb061590394113e601585e682cd417760c7b050d83c6c14b6085b1a10998928fcb56e5043383b7c7bf62337157d8e8d4b6f20eab04d5826cc1766080b068582f2c185676e50642837941eca0b85074283abcda4a29b52772828fc179a2928a772c26b4e08976e5b1b29e392adcb57650693835bc7bf62337157d8e8d4b6f20eab04d5826cc1766080b068582f2c185640e507b796394f1cb69a53a0256396190a0e85059782f34da4a29b5149450396135a77652a7c837941eca7044bbb2c2e14ce495765925b9f592cecb080105368e854d6123cb7051082a441c2208b0b1b2c26b4ce4a54f8beb2c20041a8a562505b083d8415220f39069c83f1c854a0c26b4b2c20041b220b9107c882144112e099704ab8235c17ae0f972d32832141d0a4585068b569968172333531328315ca4cb0d4530a258996123a09ad35dc838741d5609ab04d982ecc11560aeb059583c34cb0a2f37042e822f41a996065bed29ae94f74a4ea5301283644112e099704ab8235cbb497ba5857382f5cc0496ba5850b83e3c1b1e0a4f07878323cbb497da5ba5c82a3abb4b4ea524d2832141bca0f6505c2836141d0a0c173ce25a696cd9238d6a4d2c36c4ad0a0c1725dc8315cfd4b0bcd0bfa8391463c94ea5840082d841ec25e3906e351a961b6e0bef300c8387ad54b1fff07c090ee411cd52a58fff9c2941a7d42a599009654419b60edb1a108286c16360a3b062383aec190e2734b452c23ac6fea0ceab852c3f34e77150a58666837d4c04940a5b00c839fafe4b601905ff57c96c0320cfeb792d456412fd4f25b00c825faee4b601906dc8393ace4b0df52e4451c96da4a2c371d91834d441460b430603830f414366925066d8cec2da4b0bbb053d8286c19360c1b06038376c75595925864291892d24b4e25050d8301c188e260116da8e224110e2b0b069a5389613760bbb3764558961a8a4624b312c391451614625840987ffc1b6273c5072e82bf41dfa0b7f06668377c1bea5b79301283e3c1b720e493812826b4a9f20de507b292912e04b093f05e690092c04b0d852e7c5009613d274050742836bc10622797060c8842419d20c1b050d83c1c42ae0e42b9e2dda141bca0be507b2836141d0a79c4b6e2c2004129a0d4d1cb883884b77145c5a88282472f38b0ccd272293b141b7225f9055c837d417c20d0f157d9361474694ec5bd628293c151e6a4530a283a3af58b70c50fef83ebca58a6a45079f54b16179a083113cb8c3cc6ea20a19060d8ad9419d20ca9050d82ac453e60d9b06a48e412e18b414504579831616e20aed14da8bd144c0a0cdb056d83b6c13b60a1b048d82c6c1e360c1b052d824ec188e0b3b075d837ec586e34211d3b830b410620871055883ac41c120a410692832a44a6d614585e68a792828b6a45372291614195d6e4585e6977829c8b1fff04ff82f7c109e0baf35c29de14d48b09ad2522c37d455f63dfb1d1a83aac135609b305d98202c1a160bcb06159c112888b0c19050c95b8419d20ca914005c11610026a292f42832d4fd920c8113f288604d61177858fff834fc179a0831147889e5cadc16b858fff83ae419720df504e7838bc55f63a3536c2c2f849b0b0eab0548826cc4395658586119a2e28b0b29b517a28336c1db60a1b058d8306c188e0c87161b897c2bd0b6a2938c48a024d6117685866695a1699f20df52dbc973e48e0a2bd51e3a8d11c746a08730755826ac1396092b0555825ac13660bb3040682f2c18564105048e87f8c17460fa3179b8284c10ba09e305d6833741dba3b3306da51c16123a0ee513708202c18160a0b0705826cc17660873063983b2c10560e6b047585fac1956092b063583f2c101a41052882c3e8c840a085ca082c2004123a1fe30fff83b8c15c6620504be822f476f60a4d065a8e5c45ce60b931ada58816656e091ca102c7f8c17462f370509837f449297405848e8392457aa3c751a238e8d410e60eab04d5824ac1556096b04d982ecc101a080b068582f2c18561feb28fc832d476f60a6d042e90fe45e6e22b6a1fcc24743fc60ae304f182e8c19ba0edd050989254175a0ae505b2831d4d61238d4a8fcc24743fc65af905718278c17460fa3050982174175a0dfd076e836d2b5f3091d0fff8bcdc1dc60add04be822f443020a4cae7cd01e44dc25078a67cc26b41bea54f9848e87f8cb6f24d7915ea8f1d4746a6bb90755826cc1016081b33bc8bcdc15ba0fc3213c82172cef30ae305d183e8cfaf15b79857582fac13660e7307558242c4dc23a34bebcc7f8c1426517926bcc3b944dc2080b0505826cc10e60eab047585fac18d64c78a8bcc2004123a2bd51e3a8d11c746a6bb9042e821cc13560cdd076e827cc1e560bb30446830ac3fd63956a13cc284c167a0e6d383c8374a98f309ad323c8e39c2fd96479848e87f8c15c609e3079e82e8ce021707998e6827c2a0f3213316299cce280f30a0b0485821cc1ce60c6b1e059cae417d62f36a3dcd3a4410017bb984d69b122b7737ec906405aee6135a3f16a5dcc3b348e7173b98fff985641bfd63b9b00c82bfa8773601905f35f6e6119a08bf0bfa8a3c47ef231771dac596e6179a31e4a2dcc3094142579b99fb28e69ab3736159272c5a6e6c03217fea4dcce6149cb171b9af5c828cc1a660e0f365c829dabd7352b9078a82a54ef82260106c28311c14360d3b11058370c19f172b98635904e2a5730a772e5c837d47e6e7b38ae5cc383cd973094504169b0e2e97358b90699829dc89731fff359c82f7ab1730df5245c5a2e61eaa0d0ca45cc7ffcde720bdea85cc7ffcdc720f66a05cc7f8c11d6293506755bce614ee) (ReplayFast.packedGroup 6 0xadf068f9ccb413d2712cabd6c24743fc66ead04f4904b4e25a0e2d0496834b41aee2bd30755826ac1b560a4504d982ecc10e608ab043582cac19d66e45061f9961410ba0fa30771822f414996ead8ff1902b4c95a0e2d0596835dc131e2bd304d5836acd2720bb30439830ac7816091d07d189e341bba17dd06da592b61002612d3c56c2004123a79551e3a89c1c55f60ac9395a502b61002091d042a839541d2e0c9f07228e79c179a38f1048a83c541b2a5b54b996c3e5c18ee0a8f2196c22e48a9a7b39075983ecc14e609b30439839cc1d5609eb05358b14cca99712d8400920b4c25b0b013caa504b61d2e0c9f3616578b61002090105789e552ec5b0ec705938329c18ce0d672e16568b6d85a09b70537827bc183e728d07b1834ccb85b0ccd3caa5b0b6905a0b77054f83afc18fe4f2507b1834cc199a4f94a416c2004123a73cd042a839541b3e0e5f235a834cc1a3e47cd06a289d828f9b0d4514f383c7c179a25971bf25cf36bb9a0ccd300c820fc1a8a570caee6dcd34839a0a3306998239413ca17e50ff2912e42fea27f319be83514d69a574ca0e6dd334c03244b92b6687fd4600a6b4cab66c35142fea62cca366c311c1c8e0a1b058d8336c1a360e072f2c58b36f99a0a0d3ba65f336cb7208beae66c32141bca0f6530c65d3361002091d07b1943341e9208c9066482b2419ee7d4ca866c24743fc64f9505be823f4de9b0d1d064e96532ee9b27f32ba6d1c94586e3b2319418a41c41456b4d93f98b0dc618d734dbf92834cc9b6a08731a235f5361c02089d074e9353678ea2afb13839fcd2ca9b5c3904f15153611d634e5135356536c89a0895054a837d41c9209df2a26822e4199a17f52626838fc135a0e1d0755826ac17563aa904d982ecc18e60eb3061582bcc7eca7811043a53136179a2d371525551361a8a0b8eb226c3924199a6b8d04ef837d4117217f518e3838fc135a3ce1070e823546ff60eab1d54826cc1d66080b1fb28e6dad71b0b8f06dc8277ce31a0df53722838fc135a45852ac68218c135d558d8fff9a2941c3a0ee306d5825f410e6096ab8c6c3a148b0a09aeb0c6c36c48e1a0f4d234683b2417920ccd07079df04aab1468d8fff94a34f91a17ef06669ca36c032091ea946c7ffc11ce0ccd21dc5f2363ffe788d076b837dc17de0dbf2f7a83d8cf419788d86669a6e4c7726019046f828dc12fe083f3b8683a54132a21f71d945dc36fb72083eab86c5fd4119a35a6a386c20043ffe550d058083c041ee208f10bf390c361dae0dd726869b436c0320c36a686c3d8c1bea7954aa86c7ffc8c1a0a2d06338355c1eee0cef074f82afc1b7e087f2052836141d0a098f0557836e48b0a0adea306c37d4e8197a0d8fff83bfc1ece08e704eb837dc17ee0bef0bf78317c14be0bbf2c925d0368aea6aa53d5a9c3d4f9ea5ef52dfa83b2417920ac705db821dc11ee09f704078303ce3722afb04dc82ae4e2d236b6adfad42e4d37263b9225c9fc94c0323dfb157d83d7c11be0a3704bf8247c953208bf28fa8fd94e9d20dcf0bfa92ce2a3eb0ab904979c5a475f57ef5b8b49a8a2bdeb1fff077f827fc1ece09d705fb85fbc18be0a5f05df82dfc1bfe0bdf04169258493717cf58fff993d41dfe0f67062f9a914a1e964f5bbba942e4fe4a6019287a83d7cd48970f58fff91a92a1eb1fff27ba8275c17ee0bbf2952837fa9eeb63753bbac2edc11ee09f706078383c14ee09373be09cdd6105a0db9361c58dd6d37263b9300c912e411be0a3704bf8247cc28a08bea2bac2004123a0f6306c2826141d0a567505648331c1d6e17f71e3a8abec4e0e72b4ab3ac7ffcb36a77b5323a9e5541e860ee707eb8203c183e0d5f063f823fc1dfe0c4f0bef93ed4167d64758fff83e54194e0d97043b829bc153e0b9f062f8257c1a3e088f078f93ed61b726e44bbdac2004123a09ad070e826ac1b560bb3043983bcc16564db53caa821541caa0a0111a6536d6123a1fe304618330c163a0a9d1ac4566d63ffe08c505938325c1b6e0c6f047783bbc17de081f0587834bc12de0db922c251ad6c0320f5ebd5ac7ffc16920df7300c8283ae56b0801048e87ffc11020b4907a48232419920cc7076387f9c136e0fb705bb82bdc1bee1ff70700822741d3a7f359d1a96de4f2120eab04d583eac10e609b305d9839cc13e60bf305258252c1e560aab04b58202c1a160bcb05c58352c18561feb056594b54135a71d524ea99754bbaa0db10ff190f54c86a0ae307e18284c1cda2e152a1a9f0d4121a094d045882c2415220be107125f0d613e20e2505f09eee41c220a90aa1adc1e4182964358ff182e8c11c60a13170a89434efaa0c15124a827c48f720c890446826d4152177d58ff182d9410a609f123dc825b41e1a084d04c48b8dc162220e8a1eac7ffc13d2097caeeac7f8c14460ae3063c82e8c8b7165d58ff18218c15c61ff907e19942293ab33cd0ff15c756190a0d850742838dc196e0db930628a6d4888a0cdb076d8286c16360c1b06238321c646e25f0a96ac39dca9aa0c8506c283a141c6e0cb706dc92352a9ab7f55206a838dc1a8a70d5065b92356dc8a60c4b86ac218c180a0b3104f85035613d25754bfaac24e413720ab9069b9b6141e6d5755863b82f345c2a17f53eaa56d56cc4a0d9b07cd8286c16360c47075d8e9d2faab31771e2e82d0c13fa4555069b839149671455585f083e62f2ab1fff3c2a83b2413920ac704e385f9c102e0bb7047b82fdc14ee60251efd8abec746a09370755826ac1b7209b305d98202c1a160bcb06159039412ee0d451f5382f3410622796bc2ac7ffc9f2a0f67047383b5c13ae17ef052f82efcc04a5625042753e56c92a084106b08231c16ce09e704d39809457aa3dfb119b8abec746a5b793c8482f1c1d5609ab0439836e413660bb305f9824ac1556080b068582f2c18561feb3b72832141bca0f65067282e141d0a45c50713984549dca080d05d382f3410623fe5051882534ceca3af1065a9b712c92b08133032827a41b7269652f8a835741e26))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x70f5201e85f9c176e087707bb823dc1dee09f705fb8203c181e0e0f115295a74fcda0b45361c820b414ed403d8fff967749fba5f2506bf53f761bea43dd20b69b434c03240a530b69fc948d6a7611046f92a64f83943dd8fff83bfc13fe0ed704eb85fbc18be0a5f06df82efc93b959dd8fff98ee416fd49dd86ff97874b37151dd8ff187ffccaba08c5066282b14124e0b27078b8325c1d6e0db70437831bc11de0aef077782fbc3fde081f2aae839241bea5ccd2cb682c3c1b7209ad182983ce41a720d4f05e783514640246cd2ca88336c15b60edb13008d0841436091b058d824ec16760ebb05b88249416520b95053283e941c120fb91e6b555761c9270f4b2aec7f8c3ffe645d0716824b41f4e0e5706bb83ddc193e0cbf055f836fc1f7e087f072490294103a0f630755836ac136608730759821ac1d160ceb2e66837d49cda098f1f0a9e6e2c8bb1fff354e832141bca0be507b2981741afe5cccb02ec204ca73a0d5d05ae82b0c1d8609c307898224c13ce083734dc83614149e0db9397654e76873a0ebf2e6650e76123a1fe3374e9da74c31a099d06ce835f416fa08fd07338359c1eae0cd704f783e7c1a3a0c9d2ca6833fadd3b0f63300c9da761dee618cab4ec36e413720937059b8fd94e9d16a9d8724820043ffe6c9d058083c042fce0f5721865b276123a1fff2f769b474173a0f9d067383b9c1fae080f060f8357c11fe0eff3f928d3d411d60ceb04d9821cc1d660df5298e92c741b72731ca58ed01b4e63b3f65062754c76ba3a406d0627822e4774d5d1d849c89a9ada3b08012c8e82204198e0cf73d5a83d8c95d9591d8fff91fb4d54a6c1d370e835fc1bfe0f452f7a57876105a7160b70ed0874176e0877047b83bdc13ee0e0f3be0829dca43a0895300e54876fcda0b4539ba50876e51a4c1cbe0eddc94b45a0e4eb60ec2b1ca1714c1daf9298ee4a1726019235a985b411be701d33f68393ae03b0db9280ec37d480d9601d853b9cdd4126e7e6d049c826e41572716915b359fb611727ef4a3f6c24743fc61fff07b19e7b4133a0d7d05be823f41cce0d67066b83bdc13de0f9f075f9bd341afd79ed84009c7b41a020df52f165c7b61002091d2576821541caa35e6af76c7ffc16ba0f43057387fdc12be0f7f04ff9a6e41b627684a576c37d4f15972ed8642836141d0a0a4f07d7983b4dada5f6d060d8386c122a0f15050d8246c1a7608bb057c962a4160960ed867483ac4e1c23750afb6db5b418360e1b068d8286c12360b1b06cd834ec157608bb04ad8d08459e60a150432883846de56d6d90848290415b60bd106548246c16760ef8acb6c22e44152355318a98d3941695616db00c828da82db0b5d34dc5f9b61d920bc906079d9b29cdb0db92b365d9b6e3720936ab36d69b41f2a0fb7074f9e552b4db762d2e36836443fce0d9706ab90cb4be2a0a16ae36de1b4112e09b70537833bc865a5a2d07875e1b6ff5a0a2d04ab82ddc153e406d21968363a80db09e936165feb6af5a) (ReplayFast.packedGroup 4 0x8ff059f9f3f42fbd56fdb09e90bf418ce0d5707bb833bc157e087f061f9f3f415bd42fd872499af2f9fb7d7d2e7ed84f412aa0d55055382e5c1cde099f044f98054163d68fd8ff19f5f4198a0ac5049383c5c1d6e086f057787fbccefa0e4935be59df6fe7a0c8506c293ed4161d6b7dbf9e83334fe7a0d332932965b4161d7d7db6be82254c2896d7d848e915f41b3a0e6707ab9e1f28afb0e4924be83e9c1f7e43bca4bec2004d8fa5e7d04808340419ce647caf3ec2004123a6fbd044083d2411920cc9056485fdc1c02089d074e837d4fe7a0f630699833349a996c7d840082c041e020dd7323edfcf4199a66bcbc3ec24743fc67f3d06999bef4133a0b7d047e8304c13de6f4cb7dedcef414de0e5f07249fcf41ec60d332e66837d4199a7facb9ded16f41f7e0e4921dedfcf41a665ccd3f9e83d8c1a660df50666971b28b7b6ebd07249fcf41a665ccd3f9e837d4199a7f3d06999a29469e96ebdbf9e834cc1c927abd268659af6fe7a0d3326865eaf6199a7f3cad5ec204c145a0e9304338299c12ae0b5705bb823dc11de0a9f04cf83afc137e0c7f053f83924e17a0db9285e5c2f6a03a50bd86c79fcf41a6650a4bf9ec7ffcc27a5b3d04eb82fdc177e0d3f06ff83924e1495b3daa9e9bc94c27a5159045f85ffc15fe091f046f828dc107e0be73f52554f6c27a0ec905e48383c12ee77c1053b82f341e8a7360b09ec2834119a1fff28ee828cc1a6608e504f285f943fca081535529ead4d83a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ff7073b9f3f418ed42038fff984f4a0060ca706cb821dc10de0a6f054f82e7c18be095f078f9f3f41a3d50038fff984f497fa08c505938325c1b6e08ef077782fbc103e0b6f2e7e9a3f412dd4bfd8fff9f7f41dfe0dbf06bf90bf2fbfb613d2d5e927f41afa0d67066b83bdc13de0f7f071f9f3f413bd49fdb09e95bf41e860ee707eb8203c183e) (ReplayFast.packedGroup 0 0xfe7a0ccd0fff984f484060b49076387f9c1d6e09b705bb82bdc1bee)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 13 ||| pos 14 ||| neg 32 ||| pos 36 ||| neg 38 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 113 ||| pos 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 13 ||| pos 14 ||| neg 32 ||| pos 36 ||| neg 38 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 113 ||| pos 116) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 13 ||| pos 14 ||| neg 32 ||| pos 36 ||| neg 38 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 113 ||| pos 116)) (b8 : f 8 = true) (b13 : f 13 = true) (b14 : f 14 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b38 : f 38 = true) (b43 : f 43 = true) (b48 : f 48 = true) (b65 : f 65 = true) (b68 : f 68 = false) (b76 : f 76 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = false) (b113 : f 113 = true) (b116 : f 116 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 27, 28, 65, 72, 77, 87, 97, 131, 136, 153, 181, 193, 207, 214, 227, 232] := by
    by_contra hno
    have : (neg 8 ||| neg 13 ||| pos 14 ||| neg 32 ||| pos 36 ||| neg 38 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 113 ||| pos 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 27 ||| 2 ^ 28 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 131 ||| 2 ^ 136 ||| 2 ^ 153 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 214 ||| 2 ^ 227 ||| 2 ^ 232).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h27 : (2 ^ 27 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h28 : (2 ^ 28 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h227 : (2 ^ 227 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h232 : (2 ^ 232 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h27, h28, h65, h72, h77, h87, h97, h131, h136, h153, h181, h193, h207, h214, h227, h232]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 28/2=14 by decide, show 28%2=0 by decide] at ek; simp [b14] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek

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
theorem Packed32Bank.L0Proof : Packed32Bank.R1.H1 := by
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
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b14 : CertH5.Sinz.extAssign p w 14 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (14 : Nat) = CertH5.slot 13 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, true, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b13 b14 b32 b36 b38 b43 b48 b65 b68 b76 b90 b96 b103 b107 b113 b116


namespace Packed32Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x2ba04ba805d43ce81cea0675869d029d404ea1c740c75c08e810ea00750fda07dac0f68376a0bb501da0edaf06da02da866d41368036a1eb583ad01ad4356a0ab402b5c1ff80ffa1bfd05fe01fec3bf81bfa05fd0cfe0e5af832d012d4116a00b41f35079ac0e68366a09fd059a019ae1d340d35029a824d004d61e340e35031a868d028d7808d070d4186a04340835001ac03f83dfa1fd507ea03eae1bd40bd501ea87750375605d419d504ea807507b57e0ed406d50d6a82b500b541dfb037e0e6a8335409a811ab803507d5435fa0f54075586d502d5406aa0afc0555e095402fd00aa87950395439fb032a067e8695414a809fb823f0095401fa1f7c1c558315011541efa0854077df002a0fca86df416f80f2a1b9580df02e54072a1d940d95c0b28132a01950f4a074ac0d28352a0a950ebe014af0e4a064a8125411281afa009587c503c540e2a1b140b15c06283a2a0d15028a048ac02283c2a0e15030a0d0afe0a1402150e0a8305015f412fb020a040a800543fc81fcb81f906f9417ca03e41de583790179433ca09e401e5e1ee40ee5037286b902b9405cb0e7206728139411c801cb87d903d940eca1b640b6580d9075941aca017c1e7df02b204b2805943cc81cca066586990299404ca1c640c65c10c800ca1fa507d203d2c3748174a0e7d01d20ed2f06d202d2866941348034a1ea583a901a94354a0aa402a5c3948194a04a504520052c0cf834fa1f2507920392fc3648164a0a7d01920e928349605240925013e80490789707120312868941448044b0e120612810941048004bc38f818fa047d0fe2043e83f1607c41bc505e280f10771706e202e2867141388038b0f62003e87ef41f780f7be0ec406c50d6286ef02ef4077b0ede06de816f43378398b826f03314098a08c400c5806f07d143d7a0f440745e0ebc06bd05a2835106af60544094500a282af00af70e5e0f22832f43488148b01220e22831140978088bfc1088117a0045005e0fc283e161f3c07850dc283cf01cf70d9e05c280e141678067b0ec206c2816143a781a7bc1308030a053d0f42049e83a1606841a85054280a107217009e0f1e832141c780c7b0d1e051e808f43878090be08840085061e87c103c140e0b0d82058280c143a081a0b814102414087a083c003d87f703f740fba1bdc0bdde010403dd0eee8377017743c0b07020302867743408140b808107014180a040409dd807707b741dba08040005f87fe03fe437f20bf803f9036ec35b83bf20add06fc016ee1cdc05f9066e81370237600dc19f90fae827e03d77807e01d743df21b5c0ef9037cc16b835f20af9017c0e7ce0cf804f901ae87570357608f800f90fbc815703de7c0ef036f203790ebc00bc879e6095c015d073c8797019e70d3c053c809e438f018f3072e032e8697414b808f3c04b810f21c5d003c0fdcc18b808ba085d07dc002ee1f9c07b90ddc83e702ee603b8079d0dce876e02e77f06dc01ce816e43b38337209b98367006e40b3a099c019dc3d701d7206b90d5c055cc057039721e9d065c025cf045c074e802e43e701e72069d81ce06ce4167203381a9dc1538053a1c9d064e0e9cc09381a72089d004e029cf824e004e43c721f1c0e39031cc3470147202390e1c061ce04380839001c87f603f6607d81bd905ec83c700f6781c7077641bb205d81b1d058ec33b013b201d90f6c018ee0ed806d90d6c82b600b661cd80cd90e8e813602367e00d80d1d0fac81d606d6416b301ac0eac835640ab00a3b82560247402b21e58011d8787039640cb20e1c061de1a1c0a1d052c80960716418b3022c010e8216400b03f33870703e64183a07981b9982e601074103a001c1fedf01cc0ecc836641fd80b32099981fb0066437da1e980bedc1d300d321a9901f60ef6c15301bda02990e4c064cf024c044c802640bd83e33078c038c867b43630163380c6074641a32051809ed82460046403da1e180e19ff030c0d0c82864043038320c19810607bb41dda06ec1aedc103000321fe907f403f4c37d017d20aed0ef406f4f02f40176873b413d003d21ee983ba01ba435d20cec04edc11d819d200ed0fb60274c11d001d20f6903b40db4f82da00da43ad20d680f6d03b6c0ad012d201690f340734e1b6c066905b680db075b61a680a690134871a031a7811a035b40ada086800690fd4c1f500f52096d00b60dd4e03a80da902d4866a026a601a81ea9075481aa06aa7e1e6c02a90654812a022a401530f94073683ca40cd80e5386ca02ca406521d281a6d814a024a402520e280629e0a280a6d0136870a010a4105300140fe483f240f90379382f2077240b921c6c0c6d811b021b413921ec80ec9f03640d6482b241990099208c987d203d240e9203480d49c0a90129201490f240724c0c903492006d0fd607d6f02240424801241f100f5b0dd605d681e240758371382e200e243b120d881dad836b01624131201881e89fc1d100d1205ad0cd6054480a261c880c8904d68122006b70f56075681ab43558155b01560e56802243e101e13c1958095a08ad00560f9683cb6072c1b2d059680cb018270d0405048082438103a5b069602968302408101013e00081ff1049681fc004b43c5b07160df882fc40c58345b80fc028b4045a19f01c2d827c007c43de206f01af1e0af002f10e78833c013c411e300780fb883dc40ee036e3830b02dc406e2042c082d875c035c40ae209700171f879c039c40ce20a7002710e38c005818e2047104380038e1fb00fb103d886ec02ec61fcc03b10ed8836c016c7866c026c41f9a07cc01b10f58c1d600d621ab105580158e1cb00cb1025886f3022c600b01f31079881cc06cc7c166006621d3106980298824c601300e310318868c028c705e6011880f343860186302180ee6820c400603fa3c1b981fa205cd03e80ce6c1398039a0bd10f6601e8e1dd00dd102e883b30674609d001d10f6883b401b47f86b402b4405a21cd00cd10366c359809a208d105660068e02cc1f5107a8873301d460ccc1b51026682d400d478754035440aa2095001510f28c11981ca206510d280528e025000cd0fa687140314604500851002887e403d37c0e980f221b9105c801c886d360b4c1d9104c8806407a470748034886a4406983a9b054801488724419200923c112001221f110788038886c460d4c054d058882530053701880e88879341c981a2303260d26829340498389bf062602268144410981222004d87e303e340f1a1b8c0b8dc02203c220e1103080d08c14200422038d0e080608f02080408800443fc01fc207e1876306f841b1a058c0be1c07c03bc20de102f00cf0c13c0131a018d00f00f70f83b801b8435c20ae01e8d0170c39c019c204e104700070e1f600f6103b086d802d8603601d61074681a306a3783580158402c20a8c028d83980198434c20a600261c38c018c2046104300e46c1918091a088d00460030fe1f0c1fa107d081e806e841e1b05d0038686c341618061b8768036840b4209a01d0d834301434121a06a01aa1e0aa002a10e50832801284021b0f0607068228401403e4383c801c8436420b2003218748034840a42060c0121f0f100d0681884344014420221870803084141a08200021c3f800f821bc105e001e0c3b801b8205c10ce004e0f00e00f6083b043580041a1c0d8303010341582080c02c1c00183fea1cc107fa03fac37e817ea03f502600460fc01803e820f4103a00efa837d605f419f504fa80d00750700fa06a0815043de8128300a00f20839040c801debc348004820c4102200420801061f800f8103c086e002e0701c00ec0836040b0013030f40037a83a040d003503e0a801af5014087200320415eb017a0440802043e0039eb83c001c0419ea1b000b01813d00c043a0208f40501e00f40901008087dd038061a000a010100870003dd703ba060086dd416e8080301ba0eba835d410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d50bda4f2a63e361fba9654c2c6c150d34a99a38892a6759215989c54cf8a43f8d28a9866a8350261530a2d18c4482a6140e1e071794c2c6c19360ca70fe38d0a2565308b51ef888ca62daa0d409e94c24441a812d2985038781c16360c9b065387f1c4b012129864d8781a7c530c9b055d4b8a676e20b1b05438329c4b021fc7064d82aec3c0e30289a14c5ff467020bfc9c14c7c6c10760d089814cd1c42b3233c914e482b744f930b3505ce8587257931f55045a4cf2668e2159914e482cd413ea0a210f508350253930835061a887262c3a08a906a04bb263b4616530f298298a75930b2906948cb262c3a1f6906a04f32668e2159905b485ca41a8138c9840087e442f220ac10590826025e931e6d0ed187db411da0a6295a4c2ab42ee13349868d8226c3d360b1b064d8266c178e16a70463896024293200106a04f9262e1209309724cc4442e1936498684820224c9308110bb84e9263fea25809524c2b4c2ba616731e24c5acc115634499424829b248931e9b10808c12250933b890bc84c1261a36089b058d8326c1a4e16a710084ee261512177095c4cd044761133898ba38ebc47b130c9b0eed89b826b130b1b06938268a7313087114c4c77441a8131898bb88298c16e61fd30bf54da2669121fb112f8834c413b63f61058d8349c40213489846d87b6c1636099b06538229c40213f098b958bc2615a637098b3985dc24e1317290acc4ec267c12159513708276c3bb617db058d8326c13360bc70ba38269c4b013e099d788c02464120b1b046d8a82617a208709904c346c1a821dd1043885b6c2d36090716088327a601321f1058d8276c4be216db0b4d8241c7be20c9e99f8c2f8c47e30c9305314f7c63e6a08b5051a8c0424be30c710fd8821c41a62236090f8c236c140e1fb10ad087cd4193d3af186388351c2e8e08c7058d8326c133608db0eed87a6c3f62087104e8877446ee3080906988350276e308bb05e38f9c266e30d47046382c6c133608db045d87a6c10e2159910b8c20841a813e718bfe82ff46ce334710acc8267415ba161c9938c236c11761fb104d08d1c62cf209989238c7ca42c3938719838820342d3d307193988d6c41a8e17471bd8c2c6c193608db05038776c3e6a26e10ad087ec26b6322b10aca89b8413b60b1b050382f1c5d631f35045a82ff42ffa0cdd0f4e8587245630c711c488326c3bb60c350f9a8241c2d3616db0fd8821c41a623c809398c2e8c6ea23cd110a88fb443dfa0bfd063c859e42b2a08951b4885a7c2d7a09bd0af18b1847ba20b1b046d834ec16f60a07061387ec410e208b506a1830841a8209a9054d820147422169b0598835ec16f13dd1868d8350419aa08b5048385a6c2db615d104384fb46178e1fc7058d8326c1a3609db056d8781c72a13cd186a385d1c118e0b1b064d8266c11b60a070eed87a6c72a13751865385a9c134e0b1b064d8266c11b60a07044d85f6c72a308b506a089b844921215197288ce042d3d2e519128856544dc217fd1528c276c64a30b1b05e34894617460b7d04be8578c2c3a2191058d8346c1a8236810f6a822d42c0e09070f8d85a6c2e0e0ac70b6d821c41042169f0bce8784c10e921918503822d411aa169e9b48c349c3e4e08a7058d85a6c13360d1b048387b6c430124918610821c271230adb0f038c2463f6215a10f9a4fc46178e1fc7058d8326c1a8e0ca70b938cb8246230a2d1e88c5dc42d5a0a629a88c59242ee1251186568298a72230ad30af54a44617a61eea9888c7f2c3da61f2a9f08c7f2c2c2a1ed306a5498462ba608aa9d08c31c42ba21ed110f04884619361dda9e08c2c6c194d2c118b6a822d268231ff5064f490462f0617129c08c578c1706161c9808c2b542c39201185d18568c1346178304218ef8670c215e295f0c2b1c2f3933e18b538db841a813de1858d8276c4dc135e18ad18268c10862a6094f0c585463c30c650bb84878610120d410eed8db861936089a9370c31c412920d4904044cb8642c20ba29170c2e8c178e1fc7058d8326c1a8e0ca70b938c98241c316bd0b0e4fd8618e20ca704d382c6c133608db0bed8a18246c309d104044f58618e20bc70fe382c6c193609db056d8a18242c309a31b308b9863b2615e29b30c568c13460b831530c23742c3932618ad18898658c216130af14b1862b4609a30b4e8e1861786161c9430c202413a208709030c768c145615eb0b2689e863e5a0a629dd0c2e8c193e169f061a8c48445420b7d04be8578c137a17fd05e387f1c16360c9b06a38781c2c3a32a1846a82cd245430c7105d182ff4178e1fc7041382c6c1936169b04ed82a1c15b617fb0ad887b441012091104fa831243d5a17950f528578a52432a4106364c486174616a10b98834c413423bc105fe82f1c3f8e0b1b064d82a1c2c8e0d4704e38781c13ea3241059a82e4c11aa15dd0b0e4ef0618e20ba305be87df42bc609bd0bfe82f1c104e0b1b0b4d8276c13f617fb0404833943b4a17949560c329c154e16a7058d87c6c19360a0705e385a1c3c8e17471ea0857f4193e169f061a82cd412fa2341846a858727a83284105fe82d4c18e215ad064f85a7c186a0b350b5a833d42dea084904d64a906145a0a629920c56b42d420d310ad0826b413e92441856985caa708315d304154a10612fa161d0f4e8327c5f030c35059a4de0615a60cb293c0c7b4c15653b8184be8587257030b1b046d4ce06174616bd04de894025b0308ad0bb84d6063bc615e292c0c5ff459020bfc94c0c56c463030b310404486061a8208710610822d26d030bc10fe0821c4116a32818b6d88a062d3609069e40c7b4410112c8184be82e8c2c3a0abd05be8578a61030b7d1040c26f42bc53f018bd2876a41a7137018b928772415b13b0186be8587256031eb914804cc06174617fd05fe87af42b7a25018b0e879f42bc529018bd2876a41471210184cd8231a7c03177104e98d8062ba609729300c2e8c16a61f530af14c8062b320999069482ca412d20d690b0e8a0061a8208c71000c266c3d35) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e289e0ac5a742c392c15861683422682b0bf305d58c3142fba1f18980ac2fb42fba3fe58b5582b4c175537e58b9287d624fcb177105318329467cb16650b0a48f9610021da305318f6142bd617eb04c082b4c3fa60cb305b98b8942f2126e584c0820c42ee12ae58f3689b143e3122e591088202279cb0ca71d244b39610021e6d0fa48ad9271cb1e6d0b8c824642e3a1e289fb2c2f4417192f65844187c941825276585dc8593a76cb0bb90fdb4ad9610021e6d0ba4824643f6d2d658fbe85fd42bf92565863882e8c1ac21f610f4b87e5c142e15e3040687d54194e17b5058d82c1a78cb167b0f8d82a9a68cb15e30b0e8f2e42d4d286592a285ed260cb0b1b068d48196193617869fd2c5df43eca09fd0bca8209c2d3617fa99d2c5fd410e923a586388794412a20c370b1b87f5c6d4a3281180c48696125a0d089f52c2c6c1a8e20a89b52c5ec43d2a1db09d52c2e8c3c7a093d0b5f824fc6032080d0f03898e42bf928a58bcc87ce2614b0a07058d8351c194e2601105449c964a3217c69d92c27f4167216d89992c27f4464b15bd0af14f49668e2159906b4886a24a4b0d690b0e4e4961a0e099b0f5d4c4962f0a2825046d4f8961a520d409712c2f842ee13625858d898961a360d409d12c2c6c14f52a258ffa8c8965a7233891fb44f0963e3616fa9612c7ee418f20cce9212c2c6c11753825845d8a09616360afa9812c200411821f41057c4bf161002098106308334c15a6093299e2c20043cda172105f085dc42ce6097305698574c17e609ab171c4bb165e120bf29b62c2b4c2ce526c598628ab12758b35051e624ab1617ba0bec9962c3084144216049e62cb1a410012cc5840085e84123238c58b9085e42518b17990b9c4c3167e8a1e6c9062c57ac14c53f458f8c859741231374585f58bb224e8b0b1b06a34ed167822260095a2c29b42ee20a89057082e425a8b1f2d05364d51610ea25458bfe8e5162e0e29458f8d85f1a628b1f911c74829b27c8b3c1106934b9163efa23d89b22c7a242cca0a629d22c2ee43b721e8e9922c98442cd922459bc082c2a788b0c710604824242f29244585d18568c134635e10bc18764c2e8e15e313c2c326c2d4d3b85840887b4c2e160d3891c2c7b4c3ee53d8586698274c15a615d304a582fac56f1318586a382aec69513e858ede85b625d0b21290fe34da1619721ea10f9c4ea1647f222850fcb8a2e2450b28850f4b8b21665b23f389a42c35e411f124858b0a8e21615a6094a9442c31c4557217810f788d8144a0a34890fd88f76440220d27058d85d6c3e61350585698334a4a0b0d4705a38a41616361f1b046d87d6c3e621fb09b02c2e8c5ff2380506a382c6c1a4e15a304d185e0c480b17c30af14e01669122a089402c574c3fe53005860987cac3da6081a97fcc329c2d4e0b1b064d8349c2e8e3c3891fcc565466f21e970fcb8fbe24bf315991a388a7e62ed2247098fcc298c7222172a9f7ccebe41a8e0b1b06938fce275f327591f9c8349c16360ca71d248285a69f31da90bd285c943b920919107cc2fcc3fe60ad30ae9857ac16962b7997648585266f30ba3145c8cb644dc209db0eed85f6c16360c9b04cd82f1c2e8e09a71008878f4127a09fc993cc7ffc2bfe15970f0f823fc65b22079155c8a6e44dc1207985d182e541aa617530af18329c2d4e09a7058d8326c133608db044d85f6c4ad129b98eed85f6c1936099b0ba38e5626d730d4719b882c6c64e12ab99d78891a265730b690bb48872279730c9b0ba34b2e618e20ba30b1282494413128b985d18580c65b215a29f9cc290c2b452f39863c859e43d1d2739845d87a6c79912b39863287a22667315d30f8548ce63b5217a505824b4e6140e3de11db4494e62b7a15a504ec4a4e613020ba9051c484e617ba2b189f1cc7c6c19b52e3985f6877742e312639864d87f1a74731ea90b024a8e62ba609730bb8488e62ba6178a9e1cc268c5db215a29a1cc7d34119a1dbe9c1cc7d342bdd28398f69877aa607308710fd885b442e620d409becc7fd474921f35061a8fb4267b335e105fe48f663fea0bfc9eecc329c154e0b1b0f8d8349c3eb609a30ad187cc45db308431b6cc7f0c2c3926d986848336c55b31f1b041d4cb661a4e08a7058d8266c1a3609db0f6d89b844ad130d986388794412a217b097acc58c43d11375985e18314a4eb30bc70fe382c6c19360ca70b93880425ab308cd0bdb4d5663e9a0d1692acc7d34187d395984d38804252b317fd05fe85af477013e598638831e43cf215950eca822542d2a3f9905f885fc43e9a0d170ffa8fda472d208cd062b4fe6618e20ba3194c82f343f9a082d0578858fc101a25991accc7d34197d25998faa8c0642c0e1f1b0f2d85c1c170e0bb505c682f042bc12a998b8882bd265330c7105d18e864124a24989a4cc7d343bdd24998fa6823343bde089f104cc290c17a215a3060289c66164e1f1b0bbd4ac663bba0bec998cc768c114a31889e8cc2c6c2f4d2d198f2185c4a6a331ed30485494663e361da70b894a4663b4608250612858527c3317c905f64b86657020d1a9b0cc57241231261985e48260274330c711c0c879443e9a08cd0b1b85edc691208709c0cc23347fd128198ffa8fda26033080d15e44806677d20ba29ff4c2e8c3e9a30e90edf8efa63fea39e91f688dd446d2215a31970889843df939e9861a8e2443e6a0c9b048387a1c128e1fc70b5385a6c2db61f270fd88cb8464822c610f7e4e3a63d660bd306554c3a63fea3b691fb4c22d43e6a0ad513b4c20d42c393b6985038241c1636169b068d8276c2db6256992f88e62272d30a07048382c6c2d360ca70f93880426cd31da30ae58772c2bd60cb50531831f42ce92c698bd087e841301246998248d22460d12869914087c9a60d336891cc4481a617fa09f517d4cb2a4178d37a98ed1822242d5a0cb105318e44410e53da9865387f1c660135a98ffa8b8a24b531fff0fd585bac3fba172290d4c2ca42c393ea98ece858725d5330a90ed14daa615ea1ef504ee8ce042c3a) (ReplayFast.packedGroup 6 0x31d506a04d9f612aa1f5f14068a194768a0b06913ecbef42bb20ca906a08346c11360b1b064d82f1c3b76365c97dec2e8c2f761fbb043d82c6c3e360c9b068d8329c2f8e1f7b06a08bad42fa20ca913008580c2c0936bd86208f8f4567a2d1d175a85f1c79520bc7058d8346c13b609bb05438351c194e17a713008c574162a38dc959ec2654122a2eb51bca82f1c2f8e0b1b0f8d826ec1a8e1fbb116e4f8f61746160306818b0f4132a2eb5191ec7f1c19361e0717c04b0f64bba2ddd058d826ec67ba0c051b2e87eec18f61f1b04cd8581c190e2adc99eec7dec6cba0c9b043d4b77616f626dd0602497762f8e1fc70f8d8326c2ef617070f038ab74180926dd850382c1c55bb30190f46821d245bb2a5d1a564f37613120d891e56830d413e938dd863882e8c13b215d9135a87e643c5a092d0af1820243efa1ead04c4827d46f9a0c350b0e85aa41a81315d85d189ad47c9a1e2d0af14d9765bea09d8932ec5aa42bb13a5d8f708350254bb09d90aec87e6415523b00962ec27841a11345d85d1827841a5a3e4d0af14c17618e20ba3168e8fd345d69379d863882e8c179a082d065f87d547b3b1db5058385c1c190e0b1b0f8d8266c13760d470be3831ec7439269d863882e8c6e3a3f1d104e82f343f9a082d065f87d5417a20acd18b648276563a3b1c9f8ec5afc159a3aa49b8ec56fc159a366c9d8ec8db47a392b1d85ca89b8454a22eb49e8eca8745a3b2601065385a9c3d4e0b1b064d85a6c2f760bc70ba382eec743b3cad0afe4a87618e20ba3175a8de54178e17c70fe38209c16361f1b064d85a6c13b609bb06a38329c10761fbb0ed38781c2ff61795147687e6413b216d90f708278415520d410404858741a6208e5051a856c42bc60b350bfc856d42e2528ed863882e8c2eca1f6504048578c3da209e115b6c34b41a11336d95d68b9b246db08db056d8b5b616360c9b065387f1c52db2601175a4c5b63b6a0b8d103287c1a5cdb306d14364d9b61746160304818340c2b7e1f5505e887e34180a1f8704cd833ea50db260117d64c1b62d4e0c9b1c488dd425f5b2eb50fe38326c775b38911f684aeb6172a2eb505e387f1c16360c9b04ed8781c4dc23019065f486b617a23ead85668bab660323281043849ab6159a0d349d56c271441592aad85d182df412fa34649e56c25f43efa34cc9a56c27642bb23e2d0fcc832a449a920ad978685bbc142e3b2c9b96c2764416a17fc9d96c7bdc153e1fd7056f876f4154a1ddf146682c543fbe09df11e685b7a7c5b09fd05e385f1c16361f1b068d826ec14f60d470fdd827642bb21f990554832a41572161d0574835026f9b0c7104c48362413ea16dd062948f36174626e1124a8276c17b617db058d85a6c133617bb05e38569c177609a704fe8b6d42bc6177d0f3e8d3363f32161d055485b62519b1fdf04ef8a9342dbd3f4d85e385f1c104e0b1b0f8d85a6c13b60ca70ed385fec5b6a17950af1823947c9a09e104044f9367f4a348d0f8d856ec3f762d549526c2f44789a258d1dc64f13618e2348d18c687c6c13fa15db041d8209c69ea169b040485fec7e193b8d85d18578c5b6a1da70bfa87c6c2f8e17fc92c6c8dd4194d398d86538578a531b2c8d05bc4c6361746348d0429879f43e3624950b0e85dec155231949146c574c2dd60aa29646c35941011348d85d1877ec2f8e17950429827f2411b291104054fc3611ca17949786c2a543ea60b530eef88c343b7a0ade9186c31c4174635f51106824941a4a08f70677877bc13de39f50b6c821ec19361f7b05e887fe2441b0adf05d182a7c3dee1fdf04ef88032501b165504aa85ed2401b15e3065387a9c1636169b0bdd82f1c177639f50b6c8b7d65aca1f989afac31c417e228f49cfac5bbc3fbe0aa9127a82c6c178e09df130085a9c193617470b0e8f3d62fea097d0afe4d3d613c221a4927ac329c13be2600947ac31c41ac217610bf887e5c6eeb09d913008edd6782217ba95bac5cfc3b7a2a7491bac2c6c178e17f50bfe4d5d62f220cb30f5982b4c17a6167306558ad2414d936759e8c82f1a4ceb17c71e5485b6254eb0ba30b018340c3f2e0aa504948201416f6177b0fbd82c6c3e360c9b04dd832ec2f8e087b054c85b64764a1f9896dac78b45a3135b5845d832ec16361f1b04dd87eec3f3216d8975ac76f4101a17fc935ac2034756b1f550ede8d512656b16290ee048ad618e208090f0888cd2696b0ad30ae9859cc516b08ab185acb60414d920b59e5485f1a7e6b0a6d142482b842ce60ad306994acd62cda2a35053648cd618e20d1b04ed829ec1a8e08091d64858742eca0d7d055c4b8d63cda1da304018300c11452a35851689652646b166d05168b51414c52c3585e385f1c3f8e0b1b0f8d8326c3cf6177b0b93830143d461fc305bc4af5618e20ba30f0a85d943eca08090af1824b4482129d590ea8587263ab0ca90aec487561a8e1747058d8326c178e16a71300877f265ab0afb05628291279ab0ca90f708576269ab0ab9126ac34441a8138d5863882e8c2f2a3fa50bb28578c10120d2d05c185c4a56ab0b1b19aac26ec14f63d558bcc832e25aab1f9904ec4d55613760a7b14624e5563efa0ab894aac98042f2931558f9d85bec6ca93e558b9d82bec6cab1ee905224995615a616aa9d2ac328c154632558ba1889563e060a629e2ac7ec4607231809a2ac98044b01245586a38231c1636099b139c4815617461e3d049e857f26f2b0d1b044d87a6c16360c9b04cd82f1c2d4e08c71980496563b4616730af58f442632b09430b0248656484a0d1a9f4ac304c14c52e9586518334c4d2b0ad306754ea5619a609d3194ac2b4c2ba60cb30b95825cc6891249586a385d1c16360c9b0afd8776c5e2b26e10bca4dc561746169d0b098350a562b0b1b0f3d4cc564e8a161c918ac2c2410113d15862982e1413d135158be28568a4a2b0ba30be28c982522b08cd041f4c456744a0bc6908ac226c7c2b278513004b8563e060c129b0ac200415620cb10fa889b92642b0c111f84488562d06))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad30f698574c17a616730af587bcc3f960b4b040587c643c521683064685c343ef20a2d17954b9ae3b460ca3055187c0c2d0637ab0f1487c6417e617f30ff982b4c3da615d30af58212c169639aa9bd5c768c2de61ef304f982b4c3da615d30af58352c189639ab853182a4c194a161490d5c20043d8215c106464daae3cda1da305518320c3e06168305f685aac13560ad30ae987e2c1296097305f589f925e57177119f28298a4e5708d105464ecae3cda1da3065182a8c19061f0305f685aac13560ad30ae985cac17d623f106364d8ae3cda08591ae587db411da282b1e15c202c5f960bd30f8187bac1545282b8f3685c644a66175d174a4bf2e3b460bf3040582b4c17a615eb0f758298c2e860ca29ae5c79b43b461fff1f3985bb4107a0c3d051e858f42d2e08b70f078307c14be1fbf0fbf833fc138a2d0b05698334c2ce60c8b06c5825e44616254b0bfa878fa66970ba90fd482abc12ca166e9aa5c2df418a5254b8400878fc631609810f108ee2c152a2601065385a9c16360c9b05bd8281c184e089b0ba3835042ba215df066a82cd4432637151d09858127717228b134582e942ee23e530557825942cde1fa9061882c1263170bc9067087c6411b235190bf949a2e18e2308b0b528ca2e462a17709145c276c64a21ddb0bed8326c1336174719854c22e492a208b91f989b8413b617db058d8266c178e330b84d38d0a246171fb91f2982aba5a170801065982fcc12960ceb0f8c85c6419460aa30ae482f242b520b0310f9826042da609d30f698574c3be609731df982d642ee22ff38ec8820442d8616689df9c58541a0a31e10b3448fce492a17950afd85fec1636169b06538209c685121f38f1082ea43f520aaf0b3787ee412ca37730aef878fc101a38f29a79c7b4c2c561e4c9c79c7df47ee60b1b05e382ff27ee709bb053d8a2926ee70a9513008329c2d4e0b1b064d82dec1136160512b9c57441a81397396c0831b252e70d1b058d82f1c2ff93e738400879b43b4630b30f8c85c6417923eb30569833ac5c6a0ca3055182fb43e061eab04d5856ac3da615d30fe987dcc12e60beb0be98298c13020a930649822842e4221b38f4485dc27d6708010f368768c19a60a2b0b558260417da0ca104508300c14060d4c9c59c5c6c1a8128b384688323261671e6d05f98202c15a60bd30b5587bac5c6a0bec9999c320c2f920aa3104687c626a6708a50531494ce426608009c99c56ac13021fd30be9484ce3e32171905e48d8ce18d209809319c79b43fde091f148c8252c16962c3385698574c2d561ff30b7582fb447a617189fe9c768c2b9a1dcd045f831b41906228d045548f4e2eba0ca29ee9c79b43b4615cd0ee682efc2cfe31d3863682fb44caa172a9769c79b43ffe30149369c5acc3b213ad38b85878e255a716d304e987b4c2ba6170b04b985dc410220c65069c4c34e6e263f929069c79b419a616730b558d85417da0a73171a87f4c13d53d538b898590c770135538bfa82df43df939538afe8a54e12ea245298a9c2b4c19d608a29f29c59cc1616177106328204412712a538b398c78444a71da30af58306c3d260a629229c31c42b5a1db50bda8782416593f939a7185ff25f270a6505314de4e10022b930f364ee4e3ffe341495c9c315414aa176f0ecf881825b271f2d17a44d64e3efa08b892c9c5f6411b1399385b28578a532708d10baa82a3243270ca70b5382c6c19360b0704238331c178e17470afe833742c3a1ea90bce825d461270c710eda85ed43c123ac29b89c5ff4178e17c7058d87c6c1a360d470bbd8e44c186a0d409c89c31c43ca20d510ffc830143b3a27689b09c79d42c460c529d09c7aa445452a13863c82a9460260ac90f648303c121e0c8f16fe85b6260270c7105d18cd0c458623e305e6820b43f3e0d7f1ece48f8e7a4628e30f2a825543ebe367d04f08fb8c163622e29f71c56b4160e084705e3876d45d6a1f53059648b8e194e2601175a8d38e3f8e0c9b0f0382cd251c70ba304e28e98c2c060d030edb8798c5e4615fd18e18b58c69460c0496b1c56b42ba20d41068d82c6c140e0b07042382cb43b6a0975059a4e98e794627a317918bad44c020ca70b5387a9c16360c9b0b4d85eec11360bbb1d2e8d9724f470c710f2883544180a1ff905548fa8c11a61f5313008350c194e0b1b06134fa8e5d6a0bc70fe382c6c19360d470f0388a8e7306161c9e51c2dec4bfa177a9a51c2dec5d860b1b0f708989261470ba30b018340c18092f2385e385f1c16361f1b068d87eec79aa0d409e91c7e04138a25229a91ced9459c92523991e8bad42bfa171505ca87d4c64462601065382c6c140e2f809911c2e8c2c060d0318e18970c5f020c710ad68281c2c0e0b1b0f8d8276c14760c47040482cb41a621db504888d70e16ea0a4892e1c5c1c3e36160717c04c70e13c22ec30f68830125d870b7b19ee82c6c13753ac385d1856b43c260b2c9161c2e8c2b5a0d3d059e85b8c12c620550be387c6c3f7617070623827643b6a09e105964cd0e18e20ba30b068fe0c103a093d069e82cf42dc60cb7102a82f1c2f8e0b1b0f8d8346c13b60a870fdd827643dc209e106a082024186a09110b7a4fe0e58061ee104f08880c4b061e550faf89ab4140e2d6d0f034d60e1252160492c1c271453053983841a82cd25307371d06388940c178e17c70fe382c6c3e360c9b068d8276c13760a8706a387eec2ef61e071b818350410123cdd182e4dc0e18e21e5106a887fe41552161d0566820d41a693503841a857724a072eb50afe89804194e16a70f5382c6c1936169b0bdd85d1c17763cac9101c7e7c1afe379c9601c31c417462ffd05e682cdc3f3e3ab504ca89a725ffb0c711b3e88df43ca20d510edb8271443fa2dfd8bdd87eec4bfb0b1b0f8d8329c2f8e296c90fec576415523cfd058d82dec178e0c050afe8790c55593cfd84dd8351c194e2a5d0b0e898042bfa26b5105485f1c3e3608350bbd834d42d1a0c0491becdaf444fa0995175a82f1c2f8e0b1b0f8d8346c3f76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x380f8bfe82f1c3f8e3f11058d8326c43aa0ca70b9389f5a57ef22e10b5e826f4555a0bfc96fbc7e446bef0ce111f2497de1a361e9b14b982c6c13360bc706938231c17fa15a316bb8268a65ef0c7105d188edc2c4a1e2504928779c3dae1f631abb8b2dc5eef15a304d18b8dc3c0e0c9b0fe388dde17fa17fd16bbc23747829357786a382d1c118e0b1b0f8d8266c16f60a07069385bec124e1e9b045a87cd4134616dd1bdb82ebc7f6e0d410ed0856842f093fb785108bede2ba21ff89bdbc78143c4527b79a38856642e5233b78ed083502476f0ba3155b8b6de1a8e1747058d8326c178e0d270b538fade17fa17fd0ad18268c756f161317304aade77ae0b1b0653882dc596f17270f938326c2d361fc704838bac2416f15a304d18cb845c6e2e8505fe4ecde4c6e3bd7058d8276c194e26e11c1b8568c134625151a2b8b8da426f1ecd131b8c8da5c6f08b51aeb87cd24c6f0d470ba38dec479a132379deb82c6c13b60ca7137089f5c706f1f2704538da442d36099b048387b6c612127d79ceb82e8a77af0a070693822d43e6a15a304d18d75e2b3a16dd0b0e4e75e2b4609a3062187e0c77c13ed785d185f0c3f863810936bc31742cba1704956bc20042e321f190fd487f24130134d785fe8de5c2ff938d78be28ea1251af08bb050382664116a1f350ed088ca24eaf0d1b0f4d82c6c133608c71db84f55e1a360d471af08a1a45651395785e38c19474ad315785fe891141a4e0b1b06a38329c4b013a5785e387f1c16360c9b06a38781c565134578f03898e42ff938578f188321250af0bfd1af087c9c2d3609071fb44de5e2b7a1ebd15564ee5e137a16bd15564ce5e133223978acc85ca43e5232c89acbc8b844eb23f1110ea4a65e3cda1da91a7c8246412f2171d0b828ea5e18ba0bec954bc329c2d4e0b1b064d82f1c2e8e20e10bfe4e25e3b460d4b05758911c2c293f17948b8763a5e2f1e6d0af582fac15a615d305f9826ac63ce17190f8c8239c2f523e18948bc7b9c523231e70ae982d2a5c2f17c90f8c4d85e3cda1da305f185c0c63a532178f368768c17e6080b056982f4c2d5615eb0f758298c15460ca30b8189f9e19860bec9df3c77d46ae92be78f8c85f2410021e6d0f8c85c64179217a905d48939a63cf09d30ff9826ac3e3217c918b349b9e10021e6d0f8c85c64179217c9043487ea449cf393305f64e39e2efa1f389473c5c9466ce0ad305f9835ac19d61f19055185f241b0533678ed185aac2bd625950531831b47cce206705754c59e3cda253305f64f99e3cda0ca3055185d0c68ce0b6d06c185dac2ba60b2b0b164d19e3cda0bed0be487c642fe620678f69834ac2c592fa784be857726f4f0d3b05bd826a42c092ba78ed18e0ec6666323b1d538b39417e6080b056982f4c2bd61eeb1753c328c15461f0319e34ea9e10021e6d1ba387a0414a2165104b882c0414e223c71e1382b4c3e660a4b0b55857ac18360bed1e1587c642e32175d0434835742f520ca30b758574c2d660b4b0b0a8caec16b21e930656858443b213c278f368768c17e6094b067585c642c2a0ca3045285d746f8f0bed04d58574c17d633c78fa18298a478f1e6d0ed188b1c15a60bf3067585c6419460aa30bae82a4c3e060bed0531826ac2ba60bea9163c79b4145616ab05f68f0ac2e321f5d0bae83532418f1e6d0b958b0cc115537478400879b43b4639bb042a8295417ce09010f80833b472f61f030b418c81c6b0e20471c23831b42e5608ab05698574c2bd616eb05318911e15260ca29c23c768c2d2631889823c30e43b2120478ed18fc2418da3d8706518324c14c633191242857aa7b0f0ceb0569896526b0f1da31b038e41c15a615f30585857ac4b2a0a63063687cac11560aab0f698574c3fa615b30fe5831cc3fe616eb0fa587c343e32171906518585411a20893046183164196216690b84824e2720f09b30be585cac3e1a0c6d1bd4823426c0f1da30b448599463f20c6c9903c768c4bf60a631754857ac3bd60ad30f69832cc17e6094b0675877cc3e32171906518b7ec1a0a0c650b344b7ee2c2a0b5917f9497ee43f61f4306514a7ee7c72177a98fdc26f42e2521fb867585bac3dd60ad30ae982f4c2ce615f306458362c2d660b4b040585dc412f21f190b8c859942c2a0c5905ac8f5ec11861f050b84876427af71da30b348de4c11263e529cbdc768c15460ceb057585bac3dd609eb056987b4c2ba60bd30fe9859cc2bd615b30fe585acc1696080b053985c343e320a2d0ee485dc414c628b30b32832c42c2a170905ac87642737708010f368d2ec78561719141585d742cc21e61172d8328a65771da3053187994114a16149a5dc20043cda1da3185982fb42e3216ab0f55826ac15a61ed30ae9833ac3be6170b05f58328c15461f03053182a4c112608c31f398798412c20d01049c859a264771e6d0af6877b43b2e1eb704768f9ca707708010f368768c483622db0af68200c14061d970f5b835b411da2e351859833ac15d616eb0f8c85c6415a61ed30ae98334c16661fcb0b59886ac793522db8400879b44ab61e810628859442c023a5b057587bac3da60bd30f798332c3f96080b0f8c8996c191a0c9d0baa4956e1002325b0b308798414023a5b172dc5bac2ba626d2932dc320c44293a5b85518320c5cd5325b8f3689bac40b60ad305f9833ac2e320ca30bae8daaa40b71da30669859cc2d5615eb178d8f66c15462c1b112a4f66e10020aeb0b7587bac3da615d305e982ccc3f9616b304558202c18da1f190b8c8926c793709810b9082b843b21249b84008768c3d8215c1054687c0c4f412f1b8400879b43b460a2d0bb88298c2cca2c1b057585bac3dd61ed30ae982f4c10960b4b0405858543e3217190652820a43f92363305f64b06e194617431b554906e3b46170f167282fcc2fe61ff3040582b4c3da615d305e9857ac10960b4b0f758328c15461f030b418e6aa63d70a2d151a85dc45e921665112949bae10021e6d0ed18215414aa0d5f048082db45cd60ceb057585bac3dd6) (ReplayFast.packedGroup 6 0x15d8b0e0c7eec3e3617c7114757b063b4669410b568d4cc2c2956c1b74082022cd830b7d04fa51b062c3a274506388569c2e260bbd0b0e8de9c2e8e1ed1117257306100209810508828c4ba0154c1845282b62c9830c7105a385d1c3e360c9b0f9d85bec3bb61ee9040482cc414895f418b9285852de83175306a98578aee83160d116d8cccca682362abda0c20143da2298cb5a0c21a42b860884b9a0c2cc416f153418b928c79c3b9215d30f8c825cc11e608ab05f59950641f24541b4a085dc2f2830b1b0fed83422d2831f09064485a24ba020c6cb0a0cd60411794141b4808b85afc83398f0b0e57906174616bd04de8d192ec833c1105e35590616fa17c31aa98d9d418a55a4185f98782c129609191fbf82f642c2942418b028572415b15c4185d182f1c586a0b1b0fc18e632c8830ba304de8578c194e0aa70b5382c6c3e360c9b046d87f6c2d0e1e47044d9de063da25381068459e062d5609ab05698574c2e560973153f831b2a70316e106a08c904ee017d818b55826ac15a615d304a5825cc53c1658184f08b174674a15d90b6888dfa93030c7105d185a943d4a08090af197a063d5a3758b740c578c9d0309bd0fc1834b42e256681863882e8c2d4a1ea504048578c1712178905be827d42b421e34ae40c2f1c2f8e0b1b0f8d8351c158e161d0b5e8310c4dc20c710bca85a943d4a15f9040485e74ce0209d51e945dc064dc215b0ab80c7ab41491670185d1828ec194e0a493580c7ab42bc54b018bfd85a6c104e228eb180ca63c13b54301951c8c79afa031e830b86574063b461dad05168d9142ee155018bb8832243e120aa0bc80c2a2411120aa0b480c768c17e617f30ff98202c15a61ed30ae982f4c2bd60d2b045587bac15460ca30b819a80614c60c930b16831b2a4031da318598bf2c2f463216ae00c9e843b456c01863885b3414860bd112248568c1a4e0b27045382c6c3e36099b04ed8361c2ef60b870f6d89b8417620b310b9882024141a0d410b528cb143f1939ff8be287a8a53ff162b06a64c7fe5c6a0bfe90ffc29f41a713eff8b52834225dff15a311bb8268a4dff0cd304e982b4c2ba6172b1e7fc2fac2cda3a7f0536493fe6b1232d49c7fc568c2f1a0b270f8d82e1a7eff1dc91bf24bdfe163632d49bbfc7df440d1277f8f6c857643f321e151caa48dfe173a15d49ebfc5f14773d2d7f86698274c15a615d30659825cc4c9217909f3fc26f41a5a08749b3fcd2bc2f21267f8ae98dd1274ff23110ed14a9fe2d5a1770993fc768c2b9a1dcd04364b1fe3b460b710fe282094184a0a250af38335c2dae0b770bb782fbc3fde081f048f8347c3ce21fa3043187bbc757e1e45046287c7c11a617f5109b82bba757f1e6d134f8a67c3e3e08d316cf85a543f720c790f1782b3c2fea0aef1c9f8334c2da60ad30f6982fcc3c16170b1f578bb4c2cba23ae9c9fc20043cda1fff1e2f877d47abe16150fd682eb42f5a2adf06008eabc17920ce10f058242c1a160ad30f698574c176616cb05e5828ac3ed617f30bd5830cc123230c50ed485f743faa1dc3058e877044dbe093105a649b7e3ea20c0d0b264ab7e1002098105d485f8414720b0b0569826cc119617cb06b58a7bc772617550ee48260c11621ecd139589eba7abf08010f368252c1a960b4b056987b4c2ba60b0b048587fcc755e3eaf04c08bb4c175223ae9e2fc200440be09811d5783384121627810fc84817e175217e10bc8889141471279f95aa82f1a773f16cd1acb8f03c17fa33af1a144b67e15de080d0ae28e67e3d9a23b694cfc254c60de16151c4285aaa5d3f0acd045a4da7e7d4a0a06934fc79b47ede32ef0f8f8234c2b8a0aef04068f07c6a3e0cd30be982b4c3fa60bf30ad585c6417da17a90f1787ee455dd3d1f8f4d88404709d351f9577820043f720c790f1782b3c63ce15d3068587c2c755e098105d485f8414713c1f8f3687ffc12da3aef14f782b4c1616166b157787ee418f21e2f0567877d463ce17c9053e8574c12720d0b064885d6253df0bf30f058fabc159e0c790ede87b34701d3aef93b78abbe3d9a32f69977c254c2c2a094b05a582b4c2ba616ab0ff985bac40de2ae49fb7c5d3415de080d133749dbe10021fb9063c878bc159e31e715f38574c17e616b3068582b4c2f223aaf06698d9be2fc209809337cf1bc3e3e08d31ed74c9be476e26371f2c4f1be12a60ccd04e28fc5c159e0c7919b64c1be42721e6c9037c79b44c66089d05514debe4dae1e6c93d7cea142bdd3baf8bc885c842e3133af9f2289112475f085d0b1c4f6be71ae383896d7c2f1c2f8e0b1b0f8d8351c158e3c4f0b0e4fabe3cda17c90f8c824743eb13aaf85e4833842eb132af95478a2bc3d9a16fe9657c260c151934af860885dc2495f0ba904c04e2be7c9e3b709457c7b3418ae089f0bdb82a3c17fe20f91ec28bb242bd61deb05f582b4c3da615d30659858ac135609c519a48d0bc178e1fc7058d8326c1a8e0abb14178963c119d342f85fe85ff4772e1f3e9417c2f1c3f8e0b1b064d87e6c13b60d47065382b6c3c0e26e10f9f8200418e21e6d186782fb43c3a161d041a82cd419aa0d410f108c484130215b1061487b44123208090ad482444174130cf8f3687e742c3a16bd046a8a84c166a162f05ea830d463ce2df706a083174175a15d105a687f442b613e4f858d8f3925c9f0bc70fe382c6c19360d471ac74c93e71ca17c9048c4f13e11aa16bd06218da3a489f0ce1056c4e13e1a36089b058d8326c178e16a71a144de3e731e27571db882c6c194e34290fe38326c6b1f0abb12c7c8e5c68e1398f86a38a63e16360bc711474863e11aa08a919db82cd26d1f1e1d0bce8572477252a8f8f6682eda651f09c5198748a3e17fa3b970bfe4b23e178e1fc7058d8326c1a360d470f03822d43e6a08d5066a85874146a0d409987ccbdc18ae089f0bdb82e8c3e7e228b13708c1b46c1e3e0f85fe8c2042ff9360f85e387f1c16360c9b06a38781c6fb13c0f96db82e8a581f09bd17304d03e57ee380e9207c77d45bed)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17d3056987b4c2ba61fd304a585cac19d6164b05f5856ac15460ca305f685d0c15860a63195d85f8c17c616150b44831b293e3306f0ad587f4c2fa63cc4a0f8d8bc43cda3cc5066985f4c15a61fd30675856acf5e30ca32eb882fb2d5e31e6d0ed185aac2bd644d0b178cf31485e31da306698274c15a615d3049585cac19d60beb055190dc4194568f18f368768c3f721e771e628334c13a617d305698574c3fa6092b0b95833ac17d615ab183782a8c19465d7105f690dc62e060c833500575c63cda17a90f2e8ab4aeae30801213885ae418f21fb9053b879dc3c9259b12fe8920c42ba6306f0eee85acc12e615ab185987f4c2fa67d810bb8820443b220b590670892bc12314271abd8876f488e217fd0be387c6c3f760aa50b6c511c6152a26011dba85b62d0e31f7d2358877f4178e17c7058d87c6c14f61fbb0f9c878542db157b1853b856e4b36215d304b98d444138a55b105ca89b8413b617db058d8266c178e09a724e8556c69e621e770fbe91ac4936159b184d58c1bc63cd49b1afe89aac460de2e4504d582f1c2ba60b1b04b9829ecb8621e150f9c51ac62e2a26011e3287ce2d5631e6d0ed18c79ca40226e71cdd8574c50561e4b05a582cac17d60bed316885aac3d561615056987b4c19d6389705518298c657616891b0b53cc69062306f0b55826ac15a615d30495825cc17d635113ec082c94ec6217150fa982d4c4c020ca7055382c6c3e360b7b061385bec124e6e3131688a67c2f4a0d77061187e12dc63160d06a182012ec635c31058d82dec2bf60bc7061385e542ffa0ba514cf98b442c1a37150402570c618e209db0653927442f8e1f1b0bbd85dc416123c810ffc520c663ce15d304b98d444bfa2520115f357f4617ba333320a053f462b620a85060255f46174649d10af185f1c137a1f1b25e8c5c1c3b6973d1864189f9aa7a31da305e5828ac2bd6164d053187c0c181975d18400879b413a609ab04c0828a417d969d18efc87a8a93a33e0f05d15c74618e21e1506b285c4c1a5a0808af68c768c19d668d1056982294418966d184de9c7028da308db056d82c6c19360d47065394b463f8e3454b168c768c114a0a630b1699e02d9a30c710bca821142d4a3180b268c234c3d4544d1853185d0c17d958d19784833aad1a30ceb0b7582b4c2ba6167305a58d44453c15f5186a085784134235c30fda55d46160e47110b8351d462dc20d2d06848308467494b5186618328ae6a30c71050485782c6a30c710ba38231c1936099b0eed87a6ce2a15551863885a9c134e0c9b04cd8226c2fb6715186a09454612220808b0a8dd1442e2a0a9513009ac44194e0aa70b538269c3efa0b1b0f8d8326c133621d50bdd859ec113617db0aec9624475920ab8ba28c5ff417460bc70be382c6c3e360d1b04ed826ec14f60c0705438351c194e083b0fdd8201c2e0e1da720489d2448d221f7d24c8857641a520b291d6483504456a0ab9048a87d9468ba15e3043a85c4c58ba0d8d0aea5264618e20ba30f0a826942b4a0ab904048578c12d20d690f56878d413e9469185d187e64bb8225390f6c8578c1a520b2905be87ab41a82161d0b1a827d2e92358910fcc977043db209111f125624618e20d1105888350410120d2928e050246162a0c9504ec857643f320d291d6487df469a94711858d87c6c2f8e4310b588c9804ba221ea70fcc85a6c177543118653898042ff95d11854a8ddd2da230a2119d25344618e20ba304d285694101215e3338087ab4bd0209a11e8a5444611d20ce906a0858742f7a265cb708dbd0417454e11863882e8c2eca1f6504048276c2fb60b1b04cd82f1c134e23250efe508463b4216f4be08c5d7417d95c11859882922d8230c7105d1878541aca0b6504049e04613b617db058d8266c16f609a7040287e0c2bc57fe1b26085872bfc31f1305315bf8610020d092870830b4e2420ad30669859cc13020a310bb85cf8618e20ba33ed082c6c1ab60afb05438329caac215e30fb885b842f860b7d0b88829147caa09dd3e708e7fc2dea0b2704da8e0a29dc31f8304de9f68416360d473e70858743d5209d50b0285e7411f6169b0f635f38612fa2c350f7e5b386bc821efca670c2e8c2bb617db0f8d8266c3f4e09a706298578a91c30a2d1802831b2a1c316e1160a9bc8281c3162b04758770c16996f618621856c411b60b1b057d8351c194e161d1f6b85ba4148973618f6882f44aac20b1b0b2d87fec160e08473c3092582aac30c7105d18276c194e7ba135808202292c30ba30ad68596c16f61ffb05838211c178e0d270af082cb4a8c257a10fda88dfc100a1efd1cff8d54c2eea09750f428578c17420aa70f8d8216aa8c339ff0be187f0cbc8178618621827e42baa2aad2bd0938843f8616e90b1a85774148a1dc70b4d87beaaf4315ad05968578410e97ba185d18329c2f4e15e30be18d52aa7430d41068d82c6cfb4308db0ad8576863cda15a90bd482fb43c3a37a7058d8351c6db232d4b4d0c2ea416320a59051c546866d8a172ab0d0c5c4c2b4e1da705d382c6c3e36169b068d828ec2f8e095b0443835042bc21fb504888292416ea1efcbe50c79b43b4637a70f0e82ef42e2639ff061682d0cb1430c6d0b959228615a616ab0af58894c17da7f21843e8298abe4315a905d05bc8610020c6d0b9582b4c19a6167336908260414221770a590c910418d973218fce8f862a6430b312b8058c8646fe15d53e90c310c2c095d21af108768ada4316730bb9886caea4316730f3982b4c3da6172b050d831b43d262ea8b890c768c2e561feb06368304cbc431f2d04568c6229c435e410b0e82d942f860b471e1282112b4434b013510c31c41746228f154b82f1c2f8e1fc7058d87c6c19360d470ed385c9c2c3a0c430f5185f0c2bc61ea527408b2342f29402185d187f0c451e0bc7041382c6c2d360ca70bd385fec2bc60b650bca9cf0618e21e150b5290f0618a61ead04045770618e20bc70be382c6c3e3609db04dd87eec10121f9904d282762e3831ea516da54706134a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49d98faa8ba7ae3b36b5935a493e643e5e172d17228d6a44e8a0bc6bb6ccbad4178e1fc7058d8326c63095ad9aa4c87e4411c262d925ac82b7ac5b315cf056f9ad242fea172f19a499364451d54d98b959a562c9b30bc70fe382c6c19360d47055d94922e1b317f51bc7543665c9e228eb06cc9804194e16a7058d8326c1176089b2bacc5d1c4b1d67598b558ca5413557b598fe79b564155d6b59a9ac85dc296b317f50ede98542a6b308010bc887e4417c25d59867082602dab32d7f35a4832cc15a63e52b2acc2fcc54921ff2bcacdad2495325498b4acc59b414da0a2d2e905456612e628b4b0acc59b414da0cad262c579662d5609ab05698574c2e560beb3a245196613a63601137f5696612521ff8b52cc7e0c137a1ea3069382c9c16361f1b04ed8769ce3a14c5985568baa2e8b30ba306a385d1c16360c9b05e385a9c410217fcb82cc2e8c3b264f48b02cc5f1cb8821f1b0b0e85decfa414f998b3982dcc15a61fd30b9585fac5d920a6cb5ccdda24c9a14b998bc985e52e73308bb179482aeac7330aa5049485b62fb330d270b939b66616360c9b065387f1c93a165998adc824628b332745045d5e666154e1ea70f8d85a6c2cf60bbb1eaa5866618e20ba30f0a82c5416ca0d650af182024137a4750a34cc29a41a717a9985d187854a9916a99841185772953316530f298279417ca08153f248b7dab9330abb064d94b4299331e6904b287ce2a9330cb30f5982b4c17a6167306558c2d2913309fd055c87af44a4960998fb287df466497f198fa685b7abe33174d2af45bc66a43208950b4a87ee418f2172f0ae78b5fcd6920cb30b5987acc15a615d305e9859cc2bd659b106558bb24107e691904528c784fc9169198ed182e8c14c61f1305328578cfc9225950fc1829b42e9a15a3069382c9c16361f1b04ed8769c89920adea90cc22c4a7d216530f298254c13ca0be51764820fcfc9217eb0be287f4c16e60adf0fc885e446bee15cf0bb8876f4102217f5318085cbc960217fd055289b842f8e1795156c8a3b2a7d365e90ba6957a452297de9b5788360c3e456de98fd482ea43cc975e985ec82e62abd317c531a4597a6b5d2167304b982b4c2ba60bf30b95833ac1356166d0536919a4107e08ad0f9682b7c5d5217f51ebf85b7ab5d352e90569832cc2e563448a974c200419a6163305d985dcc2be60c8b06c5828ac2d56166b0af58f1242ba61db304f987fcc1316082b0bb585bac8cd2083f0be29b9a4d5920c0132b4859b419560bd30f598e32410021e6d2ad482fb4598a17c904148e31471c9656984008b60414da17710668832ac14620d0d05e9879343d661f210bc85b9a6100275290437926a4c4d20980a334c79b460de2ae524448328c2e32089d3e08589a610021e6d0ed193ea412321f191862822842e420ca105f683474163a6c010b6f82a345b020a2d05a68298c15266d20a7d4c20043cda2d810536832ac17a61eb326d498ea417da171d1dd758ea63cda0c690bea85c6418ba0b4ca6d4c200416421790aad4c79b418d217d50b8c831745b020b4ca4d4c200417460c013194820fc8e5254a90ae085b0418521fc905e48573cd8020aa50b6f9d2a4151a0b0304c18778c2bc60b650be19652473fd74a9951a8c512a9531e6d0ed1824643e3230c50b3482fb41a3a0b1d360085b7c151a2a3505168298c2ee21665040887a228e530931045685c2414da0cab05e987acc2f2163298f368c1bc55ca0ca30b8c830a4f821752984009072413026e290b36829b4546a0adf0b6f85fd47afe083f2cd88eab42b9d6e29855587f4c3e965a29041f9c8a42c623f08ad14cc1bc55ca0c2910635c8a63cda17c525e4825e44672172f2a14830a4d6820becaa14c79b43e3230c505f683474163a50290fd285dc2a0531da305d1858543e0a0b2504e18298c3bc608130af182a343eca16df0b669f52297931e6d0fff87f24f99209191862876a417da0d1d0b7c82be415ca1f25048285dc44b2a225305a68bd6414ea167ca0e4c79b43f5209190b8c85c7417da0a5d062e878c4169a79010bb85ab2610020981056085dc4115a3144a164c30b42e257cc98f3687c642e322ad7041499922a99316d905b288c9289930c710ed182e8c114a0a630bb887c4c161256c0a064c9b9c57ce086f04b285cba9e931e7d0f5195d261886161cb3a4c8a3c15bd47498bfa82b7af69309453600821bad69308010fc885e4419c2366eb1a4c7d34750a16debea4c9254b292201106538269c1636099b0afd85f6c5e295949869385c9c16360c9b04ed82fec5e29414984088dc22fc930cb30f5982b4c17a615eb0ba58ade2cc9317d3043487f4c2b560becb524ce39c2bc54a499a2e99602e49328051a91549261332159906b4825a443915c498ad18268c3dba3ea8ba24c768c2cda0a6d051689442f09315e5060956126ad126049374499e2462ad5049965c8ea12c09309df1cab82ff47aae0b1b05039de26116a16d5218459e2618e20ba30f12824943ec616ef37448a15c17fa0d4705a382c6c3e360a07069385bec124e08b50f9a8268c2daa0cdd06a0876842b427288a0c4c2a2c13163484af44c7df417f96e899acb8e95c2ddd76898f6e8788aad130d1b0f4d82c6c13360bc706938231c67b172898bc28788aa5130c7105d182f343f9a0a431c7f5b22615821f90a644cc11c123174898eea87c6c100d648985218568c4e320a04ac44c5f14733d688985ae87f52911309ab0b759ec22a11309db0eed85f6c16360c9b04cd82f1c2e8e09a71a2a59c2611363e1519a45ec2660de0aa2ad84c226c7c2a3794a584cb864565173098fff828e4ea121e38a184c7cd450320c3514005b4262caa1e55059a5d42614ca0a7caa84c21c453f61ff8a284c57dc177249093ab887bda92131e493478927c4c5e26009053b876f4d0e21e770f368f3143f420cd30b698274c2fa60ad30f698574c3fa60d33065985cac19d6170b04b98282c2b560ca30ecc82fb43cba2b450bae82a443c7160098f368768c83e23cc5066985b4c13a6) (ReplayFast.packedGroup 6 0x1fbf04bf8358c2ec61e4f3af28294c2e2a0a950eca82e5411a6177f046699d64be4975e5bd72947942efe09533cf2d9d64cab267f93f928574ce18951e584919db94a40a5d0504f282f94102a7e48bb72c7ee418f20caf3cac85f3af5cb174d1acc823342efe7ce524ec54b962c0e1f1b05c38fd92f9cb0a07048382c6c2d360d470f938f9645eed44e5a0b285d349aca6b650aca97d9481c950e5846a9839677021efca072cb5648bb23438afb2c31c4426e1e5104a882ec411b60b1b2eb28351c69116b6591479f664178e0b1b06a38329c416e6d64aeb2c7d342c6d6d6596ac8b23a9acb0c7105ca89804194e0b1b046d8c1b43ca2095105d85c596172a306d130058596591e228ea0b2dd19414a616530f298254c13ca0be5040a9a994c0ca32af19475a99698ca0c792e3290994c4cb15b7109b5099695321757109b5719617fe4a990b1753196515e328eba32d9d64cab267f93f928574cb0cb5ea528d292e14fb4a7fa53032c7ee418f27aa4bfd2d9c24a112549935fc85c544c0276410bc887e443bc208e131d2876f45aca6b10b1d2dea943efa7998bed2d52642f221f910ef082384e34a4a850b8a82a54172a0b530fa99f092e34b1d95335254696116e15b705ab9c3142f6d5ea58469884dc116e15b721bc99a963f720c7939525ea963cda1da3051e858f4f6b172a5a15287d5cfc8a1756a152c84dca93254a53862856bcd692162eaa52c263cd6921e8ea252c98dc403178a58ad690294165a1fb5057e97904c14b08350b7a50296159a3018bf92c25cc78915f25aa4c85e443f221de104709f09417467d250af199c24964b0ca70b5382c6c193608bb2bac5f49618e20ba305e685f34105a6625058d822ec160e34710fda82ed43b7a0afd066a85f3c3dea6b490b43832bc3e3609691c595989613760a870f7a87df4195e1f9935a4933142f9d62258bbf917643b7d7c2585d19bb14fd8a15e333848329c154e16a7058d87c6c193617bb05e3859ec2e8e6bc52de29a5642e560ad30b3990524d6b215af36e2858bab78b4dc5379c5af16d2b2172b0569859cc82926b5904c787a3cdb8b1dbd16b253716118a0d450ac79a5642e560ad30b3990524d6b2098f0f4787df4a2220ab8bf62c5dfcc70a1e4eb762c31c417465cc5058d8346c150e0ca7130085f34105a0cbf057a82b345d5a0c3514c457316140e49d93cdc533163b7a09d90bdd87eec16361f1b068d8351c197634a8b862c23148cd150c5863882e8cae8a16250f12834942dde080d291c55d162fea0ba32f22828743ffa16030f0187f7ca93271450fe38326c3c0e172724ec8e7fc2b7e17ff2ebc828bc928a63850fa7525163b8a2b74b8a2cb9145d6a09af35a4828bafc8b549935a457916888a0ac90b6487b243dee54990bc887e443bc208e13a22829dcd6921e7717228c4546b255c458ee282a62d88b08bb36cc82aeae88b1dbd0f6c882d45d694445a1c2859543caa1f9f0baf98112e08b0a0736cc8781ac08b54990bc887e443bc208e11b3e876f4139e6b5935a493e64165e172d1bbf52e162e9e0bff04628b8d2c70b08c5379c50e16950a09df2ec2d4224451e7d9905e38209c1636169b065385fec142e1fd71370938e42fbe084f290c87914118a0945041f821bcd442097d0fe1900843f0639fea542c31c486f25f050bf885e5c6d3e3d1f284488a3cfb320bc70be387f1c16361f1b064d82a1c1a8e0ca70b8382b6c15764d78af82c31c41746640505e685f34105a097f3b02964143c9e5d050b598574c8cd2177f0be294812ba0b17910fc88778411c25a390ede85f3cd6925e04ac82c77144eae76d90be7952642f226b490ef097816195e1f7d3d1c8b912ec0b1e452902823141a8a1e4f0537891544eae2e4f14ac548162efe1ecd251c8b23cd0722e45175a832bcd69217ceb202cda7c7a3e50891147962249a720bc70fe382c6c19360ca7056d991e4f7f2174f046282ffacff30ceb152485baaf7f3588918ff991e2d7f31e6d0ed1828f42c7a08b71370962242dfe6b7904a78231418ea228f05e385f1c3f8e2c8f058d87c6c19361f9b04dd8329c2e0e0adb2a4c85e443f221de1047082714a0f2166d0536830b4151228490b39879cc15a61ed304a5822cc81f2085936ac85e64155e1611221c8b314174a60f985ac8585281f308010fe78fcd43b7a0b410b60821d41a820919049a8c484be416b798ee29436296f308010bc887e443fc25d58a1bcc56dc83717d79aa4c975e6d6b251a134ac535e618e2647906b082d843ec240b9062b949e41a2e68390bc8929e43b8a34711b5485cb414da4f990b959ad6415a61f6720a48f49419cd4a7985b39b1e4de715279856687d541a6a2865041a88382d8f31e4504628315c3d9a27d6b23cd34e44dc249d92c44952643f2277b93cdc541e62e561f2b056987b4c2ce60b3335ac98ee2ef7369590b9587cac15a61ed30b3982cccd6b209c531dc54ee62d0608a2b1dcc2b8418e20b411f848350416120c351890996e610121ed13b805e6e63b7e0a4f0462945642ba61ff30b75919a283730c710f2882d443be2228f05e385f1c3f8e0b1b0f8d8326c1a8e0b87056d82aeca9321791239c82d5c9e7250b9056687d547afe0b8d0fc685edc185a0b03192292222a17316372f9c902e62f8a1ecd155b57ce62f6e6f3998378ae9a9e731e45046285edc3d9a340ea39cc771461b20acd0b1b9a5642e560ad30b3990524d6b21f571e9285d5a9a7361390ee2831c417465fd90b12878941a4a1ff5291c827baa273321530ac584e6163e1ec50ffa8cd24a1b20b3ea71cc577c193e1ec50b778277c80717a3997d487bd2b47317fd1ca287ed294730cbf0b6696122a47354990bc887e443bc208e1221c824bcd69216cf0ede8dcb288731f7d065c8c45417f96839865987acc15a60bd306558acd2807360d90bef97f66cfb216f70ffa8cd24a1b209f6b3ecd6b64a932179134ec87fd4669271d90ee791764187e69590b9582b4c82921f2f17228e2a4640145d985668b4e44c6e2818b4ecc20346f1d))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8db0eed87a6c9a5b1fb1043887b442ba23770a296c7b34c259792d8f668e0dab25b0a0b068582d2c816a1614a896c234cb111612d85d1878f4127a0cb70f7f8234c2f8a1efd05e387f1c16360c9b04ed89b847759722d84ca9c592a45b175105d8588b618e216c51e2a5f0b63e4e09a2ae16c99d42ff96c2d845a87cd411aa2768aa16c2e8c14f60ca735245e0b618a6367505fe5a0b6148615c50ad15c0b611460d1d0651580b6752e0aa2a016c34843fa97fcd8f368768c3e860cc3053185c0c17d967cd850389d145a517bcd8ed1859b467e20a6ca5e6d2c944c0173cd8ec782ee458fd63cd85bc82812879b099b04535f73619361e3aaee6c2a7c3fae1fdf04ef82b7c2fea694d052985c54152a0995046982d4c4c02083f065382a9c2d4e1ea704d382c6c3e360c9b0b4d8266c2f760b7b05e3859ec12f6174705dd85f6cb29a15cf0bcc966c42ba617330b59825cc3e16664d06388c1bc2d5615ab056987f4c17e617d326a685cbc3efa2d650f9c832e4bc8215a90588833a4cb32080905bc857243da21ff8a6a6df60415ca177104088764419c25514aca6c76f47439694dad068254c989a724d059282a942b9e5089114782f1c16365a4d3326c23348c9b48312fe89aac2b49b306f35ba9f6042e5d724da84488a3c4dc208270b4d85fec138a1794a626c31c4174a1e15048a82c54831a1dbd284488a3c178e17c7058d87c6c13760ca7041d87eec100e17070ed39b6343f3209d904f082024e56a0bf3056985aac60de670d14665b63617461f7d0fb2938442bc609e11f3f91d4468ba17130aec82e743c8615d4a0c6c768c2b9e59b10ae9825cc169608ab05f5858542e4a08a50bb88298c16121f132844831c41012470d206482fcc2fe6080b056987b4c17a60b6b0f7599c342dbe28e73ef4824b42e9a1e1d3f20825f4c8823d610efe59c36199a2ba6a386c2e8c60de6709114785aac178e17c7056982c6c3e360ceb04e38329c107617070ed38578ccda209bd069685b7c8ea217130666835041606164304519f904168608c304be858d49a2a086ead06c20fcc6024b01353a8573c86ea4ef5377a82454451e0bc70be382c6c3e361e7b06a38329c3cb6177b040385c1c188e1da70f888f5fcc3ea172f15f398fd410de6df50ed485af4cb32161d0be487e745da563f5863882e8c16ca0d652b605b7d610de0b790ed4996642b921ff90402857443da21f83062185754af4161f5863882e8c3eca17652b605bbd62b8a2f14a77ac7c543c2a6709114782f1c2f8e0b1b0f8d879ec180e0a8706a38329c2f4e177b35ba85cbc8eea0c7105d187a942d4a15e304049558416fa5e81043782de453aa1da9062199a04cb325c810ae4828128eeb2c810b5e926042c396b75863887df466aa5375858885a941011437585f987fcc2b8a0ad30ae9859cc2ee615eb04558bb24451e0bc70be382c6c3e360ca70ed39bc644dc23d7f0b6f87d34b4ea1795226482e9441f15a75859299502d4eb0ba30ede98704bb6a0bf30569859cc2b8a63b5137088a3c7afe0bc70be382c6c3e36173b053d85e9c107608070b839ced4164a1e1504d28569441f215e32ab082df410de44b50bd285cbae76b0c7125248ca2ac76b0ca7058d82f1c69ad5db59a6b82f1c2f8e0b1b0f8d826ec194e083b040385c1c3b4e15c50638932d43c2a0b15395a8202468ba09e1162e85764bb8233a504108e35457aa15d4b95ac35942eca086f0b9787e643b5236191f42532d6154a2f14ba5ac7854134a15a52ab0512d618e2179504d28202416224d11055c542d62dc20808b05ac7c242ee140b58f3685c747d5e75e9048c53cd63fea4748bb9ac2f44a66a258f068d8226c16360c9b046d8776c9a695335845d85aec1636169b04ed85b6c9a6b26e104385d4d62e8e3d891b5c594d611760abb0b5d82c6c1936169b06a38329c3f8e1f2719708945413f96e359d4a99564cff250c4ab1ac7da468e166358400879b43f2a0855062a829543fce1dd7057b823bc3b3e0b9f042f8317c1abe0b5f048082db4116270951a088327cabaa09950eca82e5416a61f5313008329c2d4e306d058d8326c159a0a0705838211c178e089b1560835042d3e0cd5059a820d4bc823952aaead6554112a16950b3c87ee418f2178f069787b3c8bb2099f376a884dc11bd6ed595d3992542d3e6a953b4a831c43b460ba30fff91c5415a609b30be5821ac117a4b152e90830b48aaa28b305818348c2c9a162b0f1587b4c2ba61e730ef5823cc2c36177105319a504161208110f8987a4cba021fbd0fe8935542bc60ca704d382c6c133608db0bed996e29aab09bd139287bf2aaab15e304de87bf28aab17250ee496902b2ab5889046f8271482a97155bb4a85b0c62a64714a0aac768cd92a169f19a494224451e369f24ec89b84178e17c70fe394364133e0b1b0f8d8326c2f1e0ca70ed382b6c574e6a953b4a91c5415a617cb06759e654185a1dad23ca83234114617510fa1856c414c61fd11a79877aa8f2b0c710ed182e8c16060d230b26858ac3da61e730ef585dc414c60b090f89820242bc616a518fd5e6563b46170d063687c341a461f2d0ba88298c2b621deb0fe887b4c53fd7695ac8a87c0c145a08ad0b868bc242f956a958b9587cac15a61ed3238a87f2c3e065c95851685c32d92b169f1b4f90294a92b099f324ada5642e560ad3238a9a256b22a08ad1b845c25614a60953046f85f14de2a2137064f5bc56d62a169ea78ac32cc12963b93307c876428e2b1da30af58cf1c6f256b1584068327a962b170d063687c0cba41631585d18f1141a5a3992ae8ac3424ea2a0ca6a68ac5ba42bb97515858d87f6aaa2b080104c082b8417526214ac8ac28b43e062e4906365c4563cda1da306698274c2fa60ad30ae987f4c19d60beb0ad58c1bc15460ca3064187c0c89a17215864182fb2a42b2b6d0af15885612320a39052c83164fc921d90a60ac26544c020ca70b5382c6c1936089b146b5a05668520bfd0bbe9d162a02b09c5063882e8c89ca0bcd0be6820b4166e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d0305f282b94114a584305f987fcc15a615d30669859cc161616b33a21c5dc410221d91067087964527158438ed18af9cb3060cd30b698274c5afe0ad30f698574c2bea58dd0fb9825cc17d609ef0ad4876a42ee20a6305d7820442d5a1e890fe885e1415f616fb058d87c6c140e0b4736165660e10021e6d2841832cc15660ad30f69859cc2ee60b0b06458362c2d562595041985dc48fba29970408856a42f520ba905f482ebc3d122ed304c087f44163a0ce10ee085e142ea20afb058d8236c2f615083840099c0c15a61673058585dc48fba081105d4999f2ce0708010f368782cb1ba17a905d482fa45da60981048e833844b261d90b681d840c13ca75039764883e47b0a15eb0ef58bc5c15a61ed30f0585c2ccdf96103b3019040e2c2a20f91ec28252c57ce0ad30585905f2cc070c6505328baa469326a03b3fe8af9c9806520386698274c15a615d30b95825cc72e54c03aa019d00e5e120cb2aa01c20043cda77fd04c085f8417521d91048c85f2414b217711769879cc10ba1ed31d695dff617920ce1264459ff617e61ff33dfec2b4c2ba6167304558e5cae7fb506d0fef8777c3fae441d0ba685b342dbe42fd04f282f945d923d85107c857ac3bd60beb056987b4c2ba61e0b0b858c79ccdfa5dcd2b7ec7ee42e5d66fd8400879b48fba17a905d482fa45da60981048e8913a85fb1da3279a87c44bb9a1595068a822543f72172f056f9d074acba50dd043794cf4eafa0bf30ff982b4c2ba616730bb9857ac2d660b4b04558e5cc185a0a2d16c08298c2ee20a65040885854a77a4d7d851887a22eafb2be7343e82b4c19a616730bb982c2c2d5615eb3d3e8c78482fb08010b0a91f74fc923d5f05d485f64ccfb0981067087642f4fb08010ed182e8c15ca08a523ee85dc4ba420a6305d4820443d121f1304c087f442bc60b410fc197682d0fb1e6d06598782c1296172b3f5e85854b1ba08a50bd482ea417d25d211769831b4123a0c2d29de832444b2553bd84008768c17461d91067087964130216d304e987b4c2ba6170b05f5824e414c61fbd0f898578c837b1f8326aa5faf63cda0ae50632829945d520c6d0b96922f43fa278bd048c85f2417922ed3042e82974c97a17e11cb982a843ce61ed30f19592f610022ad304c05e2f62f520bd91f578bb4a917b0ba33b9e94e849dc215e339f0959041606173d38905dcf617466f612e908778c2bc67ba10be182c6c1a4e39fea99ec79b42ea21ed10ae885ac4987a0ae50632829945d522ec515f39f8f4618a2ed3068e82c74b25a384105465f8f6174617c9176987e746e120ad3046585f2c2e560d6b3536831b43bc6172d39b08578c2f8656410b5e9ff82987b41dd05698334c176616730bb9857cc161616ab0af592f748fba1ff3107c8574c2d6617710408876443cb20a38a3eec2004c42a09190bf08986297bb08010f3685ea417520bed04c085f2419c20b550ee0820cc14661ed305e982acc2fe60c2b0ec8952a410220930a0eec2fcc129608cb0be5835ac57ce161504529a9b4185a58dd05f48ee4c3c3a4cdd04de87e0cc3424d5504be91b0299bb0ba339b08578c74221f1305848baa2b1bb495d048c85f842f924f14a86ec20043b5217a539ae830042fc21e312dae82b4c2de60bf3192793c52b6bb0c8b06c5825e41609735d84009257415a60cd306458362c1302097905e485c144672091904e1858c4663220f8a4aec20043cda0bf315f3824642f920bc917698260410ba2ad2ab2ec31c43cda0ca7055385a9c134e0b1b0f8d8326c1336165b0fed82dec160e0bc706938216c2c76089b04bd85d1c2fb6669d0f6885744e6a216b10404955441a820b090524878842e5a599d0437876a42f4a3f0906368baa48602177104e1859cc12e6752105698574c10ba0bf33ae882462b33b736104de87e0c3dfa39ff04be87dd416ea161d05d085ed43d0a0b9d040259a7610021e6d318e82b942f4a0c650532821bcfb421fd10b9883504168217713ec0859cc3ce6097306b982b4c3da615d305e982fcc3c161e330b258274c63ce160b04c0902d42fc26de905f685f5415416b1d86a098c84dec254612bd058c76fa3a7da0a18ec20441a717d1d863887f44cc3a0ad305f98252c2e56161504529748418da0c2d370e82cc42e62080906a0978762dc20d08b70ec21bc16f21da91b0c87fe2cc3b0c710b398322c1b160979119c821bc1662173104048350416821771045694382e83b54991d4a9ad22c83b1df5339651076e75a6f6d056f963b4bb9a1595068a822543f72172f20f68268c2b460c4330f685a9c134e0c9b04cd85d1c2fb6161d0fce87f0c10de1da90438831c43cda1ed1040482c24860217711769859cc2e3a0ad305f982462c3db5b2d13eb507b618e20d27059382c6c3e360d1b04ed828ec3b4e08710f688574410120d410584824441a6267010524826f43f06172d0b89830b489db3f0906365e3b6590a16deac76d7734112a1f4d0b6f9a0b441326c0106938ac5416f16f6d8b298794c13ca0be51764883e47b0a7e490af5877ac17d60ad30f698574c119617cb06b582e2c3d96162b0545826ac63ce4a99120787eb4175a17ad2ee6856543f72172f14cb821bcd80216df353685d4417621fd136365a9b63cda426d1dc982c741a3a0a8ca136c5f241792175516575b1b610021e6d2c3685f2417920bed31d482602b0db0919186282ea43faa40e0a836c7b349b5a5fad0edb9d6b2bf5b0c712f568794412a273ad05d8856543fea5bad9c0788b84451e0c36b9d6c236c3db60b1b04cd8351c194e08a713eb536b63fea612cbad6c31c4174616031a8a8349c114e0b1b04cd8346c13b61edb1370934b2fd5b1ff5289657ab63fea2136b756c7ffc2bfe15970b5b82c3c3c3e095f053f823fc3bfe0bdf0ae287b34995a40ad109b857d495314cad863882e54dc220ca70b538269c16360c9b04cd8236c113617db2696502b63ffe21370afa8c9e43d7e1f4d232c9f5e2ce5b1f4d232c9526496f15b2d86388351c2e8e08c7058d8326c1336) (ReplayFast.packedGroup 6 0x7c0b846d857ec1a4e08713a05c5e5417f215a2b205db0441aee700b0bb29a02e3cee4293286e5c02e18e2080904ed8a4142bb57ff38f6885a94aa116ff385988c4943f6177f3b779859543caa0955067787e7c2cbe1f5f066f82a7c2f8a08d30f6682e8c3d3e080d069a8281c120e0b1b0b4d82a1c194e1f2704d18568c3f0615e305c98764c19e96ef386389e78c2efe0c57044f87bfc2f6e17ff041f82714cd660a530b8a82a543b2a0b9513008329c154e16a70f538269c16361f1b064d85a6c133608db0fed82dec140e0bc70613859ec1136174705dd85f6c2f326073065982acc2d661eb3056987b4c2ba60bd30669859cc2ee60c0b0b55857ac12161ff318f385d2c19566a730b0a822942ee25b930584856bc10121ed1043882b349e6a41b30f9f5a9ce10021e6d0572902d417da1f9d1862858742b920bc904c0878841a8237730ae88250c10e21dbf0ba691504d07160738f9f82034814a722d0edf85d34836615af25d98299418ca642317549480a97670c7120819398c114a0cd304e99748415a615d30b95825cc18da1771061682c24102208090ec887b4411c20d08a0d9c7df45aca36851b8a835046ee632c51d0959aceb0a656d33c1987cfc101a228b13709f2cc95321fad3af15f2cef8666d33063885dc4161208090f6888a3c3f8e0c9b045682b6c2b621fd13b99856bc10224e630f4488e142da577338fb2825945c8a1f7d05e387f1c16360c9b0bad82a1c2c8e0adb0ad88c9043e616d338400879b42ce61e7304b9835cc15a61ed30ae982f4c17e61e0b05c58274c151631e70b059398c12f20b990ad78259416de37af176985f24123a0919046c87ea4bab17c33863888fcc164a16a50b0a8202412960b0917845e0ce3b460cb33f2482b4c164a08a50b39857ac14c617710f8982c248fa61ff5184587cfa8fa70c7105d182c543fea67cd284499c2410121f3f0f6888a3ce8b26c2d05e385f1c3f8e0b1b0f8d8326c194e083b0b8382b6c2bc615b104de91d4461a60d41049a8c482ada70ba5057282794b5a57ad384068f47ab5a708010f369094c2b5e6f53065982acc2d660ad30f698574c19a616330b398302c2d56090b0ff98c79c816a0b9905f68eabc2cba0a5d21115bd4e10020c710f3687cfc101a228b1e8f8c22c2d4a080905849294c11c20ce10bb8859cc12e60d7305698574c17a60bf30f058274c135631e70b0582604816a1e2105f68ee4c1a821f9d0ae48574419aa2a970b109a054528a1d9aa529c76443bc22e450fbe89e7a84a70c6505329d00c3e7e080d1852902943b7e2ea90fa69cf8ab0a71595068a822543f7215af214993e4c18ca74031f009908a9f274103045296e4c9cc65a930afa8b5fab72708010f36832cc156616b3056987b4c2ba60cd305858322c1b1616ab12ca820cc2b661ff318f391f74532e17a905d482fa416de2ed304c082c7419c21dc10568990743e9a4112ad49d398c3e7e2d7f0efa988943e9a5c92a149c279417ca7502ae49c31c43b460ba3286e82dbcb7c6410304529748482264e63066985b4c13a60ad30f698574c2e561f730b85825cc17d60c6d0bb88298c185a0b09040887c4c3d121d910fe8823843cb209393a89c7ef4a226080904ed85f6c1636099b05e38269caaa951138f6889b642b6141138400879b419660ab30b5987acc15a61ed30ae982f4c19a616730bb982c2c2d960a2b041987fcc63ce0cab0bb891f7418da08110ad485ea417520be90f448bb4c3faa09810fe882c7419c21dc10ba8834342b62164d046d9ef8e16862f7eadf1c319414ca2ea935015cf8ea4066422a9f1c31c4194e09a7058d8266c11b617db14c05d78e2ca61e5304f282f9498c979e38be28234cb6460897059b821fc1afe09df0f669d28c197e56e304f29928aadc71da328b18334c2da609d30ee985f4c15a61ed30ae982f4c3fa60cb305f987dcc2e160b8b04b982fac2d1615ab0b1f82034e2c63d85045285dc414c616ad3d91832bc57ce58dd04088a65c2b521d910f4493c5414de1e590fe88787412721fbd24b1856541a2a24ff0fe1858741a8e0b1b046d87ec292c72c8f05fe5c58e63c24722a8b1dd98cdcc60caf273183194c8456e638fdc9528a9cc7482320815d98e19660ab30b5982b4c3da615d30b19859cc18160b0b0b55857ac1216081b0ff98c79cdf4615950fdc832bc63c27823046d85b6c1636169b0b1f8351c120e080d36165be8e10021e6d2b5182b94816a0bed18628597418ba085d052e8c7ac179209810f1087fd44bee0d410ae89e68c195e76430b1f5e68e3b460a650bf08298c3c720aa10b2c87f44182617b1058187b6c879a3514ab51df924114a25950b1f82034591e0bfd0bfe87ef412fa16bd1129858741686358906a35d28e17a25288aa51d390c2c7d64a385f28bb2495323d85107c857ac3bd60beb0afa82b4c3da615d30b1f8782c2e1631e7337e91c8e195e7b238fdc9d90ab6470c7126a182d842ec20bf10f4b87e5c142e1ecd39d69470cd44616530f298279417ca2ec9254c87eb441f215eb0ef582fac2bea0ad30f698574c98ca1e0b0b858c79c3f7266fd06735a88ef8461e1704068d03aa447380f11708b9128447550104c05f08e2b2a1fb906739e08c18ca74033211cbb14a8062be6bc11d040c114a6fc32411d008c15a60bf333818af9a804708010b3982c2ce8856fc38400879b419660ab30b5982b4c3da615d30b3982c2c4b2a08330ff98c79c2ee247dd040885ea417520be936908bb4c13021fd1058e83384a45a1dc0a8e1c768c19a616d304e98774c2fa60ad30f698574c17a61fd3065982fcc3ee6170b05c5825cc17d6168b0ad58bb243c2e080d21a18f614114a1771053185ab43e2660c3067387ee4681d60c395f396374102229970ad487a243b2216e70fe887964681e0939068a87ef449fe1fc316d79b38286870ba536a18c78419cd6d438fdc910e29a870c7105d19cff43c4a09250f6b8287c2e3e16ef0f668b2e43bde5643049787ee413de4e4384069d90e591e2e44ab21c20043bb2))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89530dd8236c19b60b1b0f8d8329c3b4e723b274085dc42bc608ad0f898a482f377508925809a8842f2a097d0f5290082c37708952f5d87b44e4355ebb8400902ec1b020b4104c082ea41a721fbd395d82c6c13b67d4ab95dc79b4178e0d270f7e85cf4a8c216bd056c85a8ce6427fe0b25dc31c42e36089b27b587c6c193617c30fd38776c878140bb86389c8ec1636165b05bd87fec160e084706938569caa76633b044d8326c3bb6328ab19dc35042e626f611b849ac74115a1de33e50554ee2d627d4b0eed8326c11360d4139b0826f43f0642c91cb9504eee75a563b069382c6c10e21ed1391d558ee134615a30be187f0c3f060c431556903aae4770c7104ed8202416123708be1dc5d34a0927f18b61dc20442fc2643b109b910eac87715e53425510ee10021e6d0fff9b36cd0960adf3da485b94128a16df04378dc2415a61e0b043598b6c2ee2097320158574c143209d304d585d6415b20981041c8247416820bed045e87e7418ba1de33a9085cb485b60b1b046d82f1c451e5d5b068a822542d4e0c9b044d835042e6273610ad856b6e18e209db051d820241aca5c10b16dc5654a29542db84ed9ee841a2a5a20b66dc5d343e9a78ecba6dc7ffc19be177f062b877fc113e1eff0bdb85ffcd096083f040a85b942bca094505b787c44ad5615950eca822543f7215af0f9f8203486b62d7f227250d6e3bea43eb30ad5756e3cda0ba30fff859cc80560ad3050c8782c10d60ad90b9e824746aa66140b0adc20043ffe622522ec87d34e1364b9b0ec8832cc15661eb3056987b4c17a60cd30b3982c2c12160c6b065596e6c163608db05e39f52c3bb60c9b044d85d1c9f36098105e48e5cc15b20a2d0b9e98fac11794f9b8f1082ea41a820d390ae887ef487355b9b86388276c65154b9b8ef0820442fc2599b0bb850e6e16f60bc7061387bf42e7a371521205566e1636659b8b2d82c1c108e57a0accdc20043cda1fff0b39825cc80560ad30ae9828643c16086b04e9826ac2eb20ad904c0820e42e7a091d05a082fb4117a0c5d0ef19d4842e5a561b058d8596c160e084705e395e843dfa08d515565c26e10021e6d05d187ffc3da2721b0ef0820442fc217710b39825cc80560ad30ae9828643c16086b04e9826ac2eb20ad904c0820e42e7a091d05a082fb4117a0c5d0ef19d4842e5a561b058d8236c178e15b11aa985cc467c215e2ab0dc2e8c1a360a870653835042bc60c3533605c86e10021fff0ec8832cc15661eb3056987b4c17a60cd30b3985dcc12160c6b065585dc4115a1e890636935f43fa20a2d04c0856c4179208db056d82b6416360c9b0b9e822f41a8e1fc731f5c7874c1c943eb8400879b43ffe08e1067083244ead616730f39825cc80560ad30f698574c3fd209b30be585c2c3cd609d304d5917641a7208d104c0876fc3f7a085d0f1087d3417da0a7d0f0e83474163a1f130546830b4a9d74f6b06a08574419aa40eb041a923aed6d60b3506848ab642c0d40eb8b0e979041a8e32510f7e53dae17460d1b044d82c6c19360bc70b5395552d6d70ba30ae883354a7c60b350af18581c137a1f1b0b83821d2ead70c710ed182e8c2ee20b0937d58202413b61ddb0bed82c6c1936099b0acd8236c140e0bc7044d85d1c134e622536169c32c2e9a0cd30b698274c115a0ad30f698574c2e561f7305f58e5cc3d120a2d0fe88298c2b621f131d088578c186a09bd287282cd2df571ed122d582004130262250fa6822b414626f210616834243fb6083b061d82c6c3e360c9b068d8351c2c0e0b9b3865516ae19a616d304e982b4c3da615d30b9587dcc17d662250fa68e5cc185a712b2e8055aae18e2614b0afa87cfce296464b0ba682b343b7e4c2b0b8a82a544c020ca7055385a9c3d4e5089185299c2416361f1b064d85a6c2b3608db05bd82f1c184e167b0ba382eec2f3241b30ad7944ac11c20c9138658334c2da609d3056987b4c2ba6172b0fb9825cc17d617711cb982c24185a5d0104049c4ae3fa25112a895c2004d856167304b9900ac15a615d3050c832cc3c1609d30ec882b642fc2173d04c08f3d41682161d06a0823545f016c2baa159d0aa9857228b2ae55d0ae1966642aaa15c2b4cfa95642b93248764288570c71047085dc4161208090f6885a94c62a0d08a015c20042ce61e7304b982b4c3da615d3065982fcc3c16170b04e990f2c3b220ce134d082602879708010bf08260417923aaf0bec82c62ab9708011b4f9eb4c451e0bc70be387f1c16361f1b064d87e6c13760d470ecd820ec15b617993ca5856bc86960ad3065985cacae9609730ae98274ce1961d910ef085f8413020b4106a085cc4186a0ba1059a85ba4468170cb84008238419c209810f10835042ba20cd51d0985882ae970c7113248764472e608e1061685dc4161208090f688fbfa869716733ea5c31c465166d4b8f6885dc4ee020811045687f44da41794b8638825944116494ba9ba910e2e2970b9528a5c8a2c4dc1614ba72587fd4dc96508913705b92e8c961f3ea725c5d34159a3a953ebc876fa8c97722d183696cb4591e3428a525c5cac19560ad305e98334c3d666b58ae25c7ffc161e08d30b475d12e18e21e4104a08794412a273ad05d85a12e17466ead3bf982b242d921ec904e48259c12ae08f706078243c191e08410b4787bdc138a08d30f669c22c162a0c950aca89b84b292520b0aed85f6c13461f1b04cd859ec134e15e31c7385f0cd0160d76a0c5c31c4101216a525455ba2e16626a8b057d82c6c11b615fb06939d02c17616a8b859885e1295170c7105d1820243da21ff905bd85dec16361f1b0bad8329c19b60b2705d88268c2b465d0b0f985c22e18e20ba33ff99902c921608950fdc879dc85266d0b04049c02c13b617db058d8266c16f60d2704d390c2e100a09a32e85c7e0c48096d0b85849bfcc1aee17a50ed485dc42ce60ad305f99637292170c7105d19f02c163609db06538202416126ff306bb9482c2bc6542d0f89879dc663242930bd29040aa4171ea50fc1965246a29) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf4b4abc5f7c2fae17c5312b92e5ac2af1db904dc85b3c6402092eb72bc22ec157616bb058d8326c2d360d470fe387c9c5dfd4a578638857c43be25456b12bc277c2dde5457050b9b15eca6a3471202b85662a8af30d9329a8236c3db634710acc82c6c13360d4704539712280af75352e248349c114e0b1b04cd8346c13b61edb1370821c4ee2e1fb0a5cbd965c3e9a0c17064f82bbc109e16f70aef9365e798a759784e9899fc8cb16597b4cb85bbc3fae09df2f8c5a65e193e15df0b778305ce79a084f050b85bdc17725697040a97732ad2f465932ac99d64cff25745056f5aa5e896a1e1536c65ca5e2fd61fd305b98d9fa852f172904b483502b92f1fff0f3c829e4169d749799c49dcd2a92f08153af15925e194e16a7058d8326c1176089b0ba38ce5aa12f4c990f348259419fa35550b0e823d46541771784d0885c2ae2f08bb05038ef5c2b320999045a87cd4118e0a210ed088522862f159914fc82662ba2f15ad04d68aa629a2f0ba3069a8281c3c0e0907058d8326c2d360ca70fe387c9c7d6d6117849a833541a821ea10b7a5b85e1a4e0b1b04ed89b84f2596617a40b9e05c3dae0b8f0f66859e492c625f7164785ff42d7a097d0b0e8351c163608bb05039105e4f6e1f34bc0bce67c2cf20b57109b5205e18e20bf105b387b342cf223b6bff3ce09418895fe78f5485e742d8e1ec7064d85a6c3e0e08fb0bda82f042c094be785e385f1c3f8e0b1b0f8d8326c1a360ac70f03835047426179cb2f3cb5fcd0726b48bcf3c9d5c5c9e24551c575279ecf121deeb8f3c57a4cdcd51e78b4382bd2c3cf0895064a87854f3755ee78f3687ffc10ba0a7cbb73d35f4ccf956e78b1887c12cdcf1fff045885de4138a6a67056485b241392096704ab823dc181e090f05878323c1082168f2e2587bdc3d9a684b04a2835dcfece1ff52073dcd9c2bed7f6785d182c54192a159513709559ca41617db0fc28266c2f8609a70af15cd9e17465167068a82254aace6a8b0fc29062c2f867810aab3c2e8c15f616fb058d87c6c16f60d27055390c2aa2cf0ba33ecc8d45413461f830be18578c134e099b0bed9062c1aca6e8aad33c2f44c9116a6785d187ffce9b64467060e8338c15c61f970edb857fc11a61fdf0f669d6b288cf686737565e19e3d9a4cacac33c7ffc17bd686784699f21c11c25387054f87c4419c209df282385d342d9a41fb342585bbc142e1ddf056f85b7c102a16e50af28251410de17f5316d9a11c192251a7318092c04f3766a2104be87f0cd4b24020a8d3c31c41a2a08950fdc85cbcea4e08db066d82b6c16361f1b064d8346c13b60ca7041d8769c3f8e4f2706a085744b14e1fd10598820249d0250e10b969ee82b14f0ba327708578ce7c255613dd08d54c1606172d0b9e9bf829e4f08010638878841b02173104c08334c13a60ad30ae985cac12e639730bb8830b4161256271b245d49e100262270f10836042e62098106698274c15a615d30b95825cc72e61771061682c242b625627863887b44e6c2080904de87e0c2e2609db058d8569ac44f0c710ed182e8c878e0cd30b698274c15a61ed30ae985cac3ee6097305f58e5cc2ee20c2d05169740416120a630fe88e8443e2653a127708578c194e09a7058d8266c3fb617db1b2450f1e1002098105d491b1c2f861fc32f209871c3f7a0d390b859e51c3da60a310f3985dc2c38f40eb27b587bf41a820bc70ae887aa416360d47302c51b1e9c8e1fd10b589e51c1a720a390fde8356414b274c70569859cc5b026d20ba63c79b417460bf3058c821745da61e1d068e9c484185a1dad05169ad1c5d521f132075971043dfa09bd0af18329cf28253e2b5a3c768c17464d7d0fb987b4c3bd60a630f89903acb8821efd04de8578cba2a4a46bca3c2c2c2e16088b056987b4c17a6172b0f39877ac19e66e47ae808e5ca9c8f15b10f68857441a82171b325d87c6c12fa3154a523c31c43b4615ad0584935f410121f730aed933843da61f1b0ef58791c14c61f1304d65a11ee83a3a952b7e97612a08f47490eef85bbc3fae684b050b82b7c128a73ad316d821bcac760d27058d8346c13b6622ca9c3c31c417461ecd342582514c50e5e8705e6820b4112e0b37043f829bc3fea163f25bd856544bee49633c03968e2bd0f1ff533438779c3dae0a1f3e0359a1ef20e5a8725fd884dab50f08d73a25830dc2b2a7d992b1d58a1e3d3e080d3b035f21e9e6a5a07238382a7c13be1ddf0b7793c1c83f6684b0b978285c128a1fb9043782594a11226e13cdd82b7a9e0f172f0fdc8e03c45c25e88a383c7b34d09609453b039b41c8a0e1de70f6b8287c125e7b2304f75b41e112e0b37043f832bcf646163ea283d641cf20f1e9730965641e18e26e07109b82d842ec20ce70b7387ee412ca4438b703c7d5c3f725222bb03c59543caa0cef0fcf8597ccdf55a078eec9601c3bce1ed706778287c2dde7c078f669a12c128a0baf25bd856544bee40fb04f75e01e12fa4f7aac03c2e8c800e081d0b7187a5c8a5a1ddea003c31c43e2274fb2cfd9fbec2c8217f13dfd87b34142d7bfb850b9a12c128a4bfb8b738785cac760d270f939f7ee1636169b06a38241cd85975fb85d1856b4176a17b5068982cb2b3f70c7104a0877c483f6744b0aca96eb283f71ecd0feb5fbeea9f616550f2a87e7ccdf656fb8f6682a7acdf70ba3342582a7c128a0d350fd78281c120e0b1b0b4d8329c3e4e09a32e858568ae9f708152149553eefcf6684b04ef825143d9a0a6f25bd856544bee163f207dd258c591e5f7b84be85ff49ef716bd0b0e8351c16360a073dbdc7cd4116a0c35145452dee3d9a497b058d8236c1a4e09a30ad187f0c1886161d04638266c3d361fb1043885cc44ae5497b86a39e4b4134615a30fe195d22fcf70c71361d8764419660ab30f5982b4c3da60bd30669859cc161616ab0af58242c195621373e1d9a12c15be16e50af282514f69262db043785b7c827647bb0f0a834541aca0b65284488a3c96026a21040487b44b88147bb8ed182e8cf376) (ReplayFast.packedGroup 6 0x1595044a831e43cf23f9906a382c6c140e163f180c8d662d6df736f0b068d662e6df1ff5251c54dbe595208bab1b7c2e8cd2de1603057187e5c3b6e1ff522b7555be10c246aeb2b7c59e4882d456f8be287b34dc2e3514b4b7dd9bc10a20c67056b961bac2df088d0f8687a0c2ea95e6f8f3682534d1121e4cbb37da9bc14c2086704f385f14d0de1616b537df1bc3e2e0d370bf785f14d0de0a3ebe37dd1bc3f8a15e70b6b99b3ae8df486f0f338795c2eee586ebc37c2cc47421586f8be297ab2d0df080d31d7521beb55e4faf0b4b822dc183e17c50ffa98ebc3c7d4fafa1d785f14849e5baf05c7859e4b89d5bafbec794ebc3d9a4acf062754ebe101a6616b1d7d8b6cc59d43af8af482ee4935e1de70f6b823bc163e4d8f0f66831e413de080d2827526befd5a1695063c9fe3c3fea6265109b8775c8f1d4eaf861a824d41a821ee1043a51abe10b271e6bd57d44e477cd5aafa4e7857d4a55d4aaf845d89d14e73152afac5785d34895e582f0be28ea14476e35590aca82254b49d44af8f6b87d34f05d58af863882e8ce85e1e2504928779c3dae08ef060f82c7c2f8a1ecd0ac882a4413de794f3c179ec8c591e3cc504978334c2da609d3056987b4c2ba6172b0fb985c2c1436097305f58bb2472e61da31d3f97404145a1fd1053185dc42cca163105d7930bc92c617fd0fde825f42d7a0d390f49858742b520b4305a38f0942c894c2f8aca92deae85f0a912c179e0bc805e45cebc17c7b34bc9d582f861b85f143d9a30d92817c236cfbf616daa017c7f9c2d2e17970be287b34902e23b71e628565419a616d304e982b4c3da615d30b9587dcc12e60beb17648e5ccba021fd139d687ec28b9f512d0aca85a543d9a44a4a4e7dbb3c3fce1dd7047785f143d9a3a851c385bb3e999e17970adb82c7ccd9f17c50f6687fd4766e1595225252b3e2cf26c56b967c5dc418ca6d20b167c7b34706e2c8f18369753ad99f1dd5059a5333e829e160d0f6699d3c798a17c538678307c69327596b867d7d3c4ab235592eb28203464dd5f4fbacb85a5c116e1e3f0406884dace9f794f0be29093cea9e0c4f05b382034591e62db18368e0dcba9f2637128a8cb843df9754f8b3c9b15c476e080d0f0b5e53e3dae0b8f05e2859e43bce09ef04069113a829f1ecd11d29793e3fea17c52527856548c9e50490ef75193e894a2885068b5693e65321ff5131b5293e3fea25f711db8779c93cd424f85ab859e4e89d5c4f8ef382e3c3d9a644eba27c2d5c3d9a4a56b227c7fd4889f6e5712fb9813c3e4e169b04839105aa09f2c8f175a5813eae2e274517bb5fe3e3cce1fe70f8b85a5c2f2e66e70fb359e3e3b921758a3c7dc79c2ead7b8f858d87c6c178e0aa71a2a5ce3e13ca0be517649f924e52d7d8f8ffa9205abb1f6e8f38c75b63e10ca0a62a6c7dc79c2d9d758f85f59f55aab1f1e8f0627876e4d31e4a9933ac5a63e3b724a99371a5c63e13be16ef0feb85b7c2f8a16cd1d425ba3e2c1a1fdf0ed1997dc2d721595068a822542d2a0c790b3c87ee4193e16ef0feb8285c13be16f70aef82bbc3dbe0c170beb85f7c109e15cf0b979c79c798a0cd30b698274c2fa60ad30f698574c3fa6172b0fb98286c12e60beb0ad58bb243e9a51590afa82a4415be460f0ef1826f414c61f2d0532831b4185a5d013b5b87f44837a1f83043787ef42e262ad30f498569c2b527be2a307d683c5b024ff6ad07c5bf472e64a0f86388768c17460c2d051685dc414c60b090f898578c9ed60ca705538269c16361f1b04cd8236c3fb616870f2385f6cef020808b7fbc2d14be814ff78f368768c17460c6d051685dc414c669410f898578c194e0b1b05e387bf43f7a2aad0f49878743d860becb2fbdb55c2e9a09df064f85bbc3fae0a170b7b8577c15de1edf060b85f5c2fbe49d70be2831c48d6e15cf0edc9c5dc109e3cc506698274ceb2e0ad30ae9857d4a1126749056f85cac12e60beb137082f1c2f8e2ec9258082c6c3e3609bb06538769c2f326577059287854b6ee494b0b9756dde3b460ba30f528578c3e260a630516831b42e5a7ba1043785e94128a3d84b2bbc5e5489920ba51ec282514c7ea086eb8bbc2e8cc92e474913ab9a1dca8ee747706a382d1c16361f1b045d82f1c1a4e09271a3882ff42ffa0add04298578c2c2639ff06c28788ae8ef5c9919cb551de492a3b71058d8276c4dc25eb6b43bc2e8c8f6e0d47058d822ec178e0d270acc82ff42ffa0b130af18764cd3a147b785d18edc416361e272adb8578c672e0abb0b5d8326c2d361fc70f939c16417f955b785d18598c12260b130bfe87f1c19360abb0b938d1c42b3232b935cc57ade2f2a0bfb064d98d5aed6f5d210bb8820445eb146b7842c9bf5c2e5e09b9371b8213c926e26e1365b8329ca26e16a6b65bc2a94a96e0b1b225b552de117664b7849485662896f0c71068d826ec3cf609fb06a387e6469520cbb055d87c6c19361fbb0bbd82fec3f8e17952a9b87dc4c66e0b6505bc87b44b4b1633785d18578c19ca15bd3d4c827f416523b80aa9bc31c41746080904728578c2b7a6398a49bc276c3bb65137858d8326c1176089b0ba38d2a2dc6f3cc50b698274ceb2e1ed30ae9857d4a1126749054882b7c2e160a0b137082f1c2f8e4b010ede987043b3263b5058d87c6c5202083b040385c1c10de74b5063885e5494922c8cb7ebdc75c109e3cc53acb857d4a1126749056f89b84178e17c72580876f4c38263b50fbe82c6c3e36173b053d85e9c107608070b838769cd52d49d7a3a49d35ae3af3201045d82aec16360c9b04ed829ec1a8e0ca705fd87f1cb5ae26e1366b56b5e18e20ba30f0a826942b4a08090af185df416224898b66bc2e8cc1321794ba6bd1d5c109e0bb90be294224ce925dcd056f89b84178e17c704a282c6c3e36086f06538769cc3ce63f53cdd51d5e178a70d9056f56d5e11760abb058d8326c1a8e3da8b1abc2aec672d43578fa082342faaf2ec928ac5755e117a08d8b6abc7b7cd2ae15f50b778277c2f8a340f056f5655e3d42))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff0aff85adc161e1e1f04af829fc11fe1dff05ef9e19cbb3dfc818fffb6c03790316796100772061002092104987b206f33e08ded640c7ffc16920d0f3ccf82a3b690315e91a91752063b4616830451823e43e8659fec240c768c2d8608a30b8287c0cdb1de88197538768b510316310bb872207d40208db056d82c6c19360ca705fd8a55341031fbd0afe7020611b616db058d85a6c1a8e16bb12fc7bc06159a173505038241c1636169b04ed85b6c4dc2ea00d380c77154401c701856687fd4138a3224dd80c7c0c1145db018fbb8587cf33e1f1ed580c7ffc148245ff0acb7cc0619d634b50b7574c06b612639f7180c22ec768a5b56e180c5b34d7fd8301bccf82dfbfa03799f05ff6f406f33e16feee80dae7c2efd9d01bccf85dfbda03799f0b3c8233b9a03a90125e68b93c166a38af0bfe8351c3d3a0b1b5080822ec4e11b901868d8271c1a821f690aee6a406140e0d07058d8266c1a360d470f5d8ce5bc2033a550ed1684079c020b1b06a38329c4c023455169485f1ce9120b34e700c7fec140e6ccefb00c768c12e60b730ae987f4ccefe4889349f85fac64a9ba018acc826643e522524f500c27145411aa0186a38231c1636099b045d87a6c133242970acc68806159a2a24e100c2b34e92d820184cc85664862e0b690b948a003d80325733b806b0063ffe1ebf056682f4467125335218b650062e560b9105699052388030ca33fe682a8bf003702d0f366e0065b02164cec00c2b345a7233891594930544ead880184d58d8052001b001e0008c1bd200316ab056985cac72e5c00184b982dcc2ba61fd304d592224cefe17eb3fe659ffe86ae0800a3ffc2da417417bff8be0826a2b7ff0c8305515affe3ffe4b9f0eff5cffef33e1efea9ffc2e8c13264b98a1ffc236c15b60b1b064d8351c194e1fc713008cc028bff799f062b5e7fe159a3224acffc7c9414c569ff9e629c31293ff0a2d28ff5c7fef33e17fea8ffc20043cda08cb0be585cac3fd60c6d0609831342e1a088d04e087c742ea96aff8fff82b243d9209c904b38255c121e0b0f064785fb43fda70ff0ba682334b1fd78ff843e82fb2b1ff168f2e2585714b1bd70ffa07f93dfc3fea1ef6a07fc294c12a6168f39bf87bda9eff477f2e258234cd6fd677f84d5999fa8eff1ef725bf8248cd6ff08c5228452dfe2d1e737f8ae287b34b1bd637f85418220cfaff1e6d0ed18330c6f8d4d7f85168e5caeaff1fff34bf82f7acaff1fff236f8265af2ff0bb91e629e792d2ff799f041f525fe3b467a7f053187d0c3e5a0c6d2f3fc5cac11560ad30ae985aacccff16eb18378328af4ff15eb05f582b4c2ba60ceb04d59a4fc60de4b50be3fc200411020c810540859843cc209610500834042ce27adf236f8248c12a64edf2b6f8359c118a0c170ed18585c7a3e369f0efa82ee4116262db05668245c451e0bc70be387f1c16361f1b064d8351c138e1e27065385c1c15b67edf339f93cfcfd7e17a30f969e8fafd7f1da33c5f9aafc14c615eb05f582b4c2ba659df06619a4fad57f1f030452922242ba60d0b0bac858643b920aa3057587b4c2b660ccb0fe58a64af17f1e6d0ed1825b42f92693f0ae98342c17d608d90bac87f8c14c54f3f8bb39dcfe3b7a573f85528a872ce7f1da305d1830b43b5a0a2d289f85d9c3b7a4eaf059a823542c3a1f9d349f8574c17d60a630f898578c2b4a2a1cb49fc79b4135672152444544fe3cda1da33d1f8298c2bd60beb05698574cb3be09ab39e892222f47f1e6d0fff87c4c3e8659df056982ecc16160c8b06c585b2c145616ab18378328c15d61eeb0f6982f4c12160c6b040594f7c117a096d0f0e85f243faa161d068c82d3412fa08350ad4824c42bba1e05051154f7e6e020cd9046c825e4164a0ae50ef485c1447e60a3905738259411cd59df8fff8782c10d60ceb065182f742c325d56bf6fc7644de722655065953b7ecdbe0d672b6fcde3c2c2d66df846296b7a8dbf799f042b5eb7ed5be0c16ad6fc2ee495bd6adfb0b28585a95bf0b91065985acc3d660ad30ae982f4c2d5615eb0b75922241956306f3c6fdef34194558df84919de7cc0be579f35cf82d24159216c90f648599c12ce165704ab87ddc15ee080f0f078223cee3e1e490afb9d17c1532087705dc9d57ce08a3018baafc2fdcf73e0a7723579f664e08a3cc50ad18268c116a0cd30b698274ceb2e0b032c2f8355415a61ed30ae982a44193617cb0fb9825cc17d60adb0fd8821c43fa217512e8082a32e8bf0abb0b5d8326c2d367c2d2c2fc2e8c3f8e16a705fe8b03c2ff9605f8f249e67c159209c90fa69699c17ed779f8ffa95e7e3dee6b9eb3cfc77d49b2e459ebdcfc2a943b7a5c2cb5cfc7924f33d4b9f8fff9e67c12be7d9eb1cfc21e449520998becfc5f1464f15d9f8be287ffc17be1fff069f82fd4426d459fb78f9eabaf33f08d3220f87e542caa1e5504aa85f9c102e15d7067b87dbc19de179f0fcf8297c2cbe175f0faf82e04f23e509f0b5c831e42cf209cf0fc791abc798a56fb054f85cd4120e169b0f939a0b42b3e1f4d3acb5427e9a3e1ff5054f5027e3cda1fff042e859f2de3f0815060a9ce3aee3f0ba3058a832544dc2594904ed85f6c134615a3058d8266c178e09a70bfe8eadc17f94d1f8ae282a7c3d9a4d16b28fc797414f9451f8adc91abaf23f15f5248f82a7ad23f704536845247e18e20ba30ad685f143d9a0d35268b8581c120e1595063c879e43e36169b0f2d85c1c188e16db0f938d4543d3e087139a88a034176a16130b04826341659441f85d19007c2dc61ee30f4b9807c3d9a1ddeb00fd36b43bbd401f863882e8cbb1e636f04e682f343f9a082d0b8b8225c126e0b370ffb82fbc173e1fbf04bf835fc15e217c50f66903bc93de163f04068b23c92c625f72fbd527be2d721595063c859e43cf217cf0f279c79c798a0cd30b698274c15a61ed30ae9858fc1296172b0fb9825cc17d6080d176489664197e75970548943bca05e1fb10fe89740418da5ec10bb8543be128a4b7b0537503bed6de) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbc70b958574c16360ad3054585e2d53020d470af5825e4862e8481046b78f873bc20ad70bbb823bc2fdee8a1789082e3b3bc399e104e6824dc3fee0b9f41e0ba2843c9dd5e186698274c2fa60ad30ae987f4c2e560ceb60507678611563cfeccf0ea685e3c21edf064fbf6059d41f1e1fec0bd6851dc217f70b278c9fc2e565e7f056985aac60de0cc31ee98ff4d9dc3cda1051f63b8610021da3667085a0418a20a510b0082c041aae083766d0828dcf4fecae16e5085bab95c3e881183782f743bba16ab0f559796415a61ed3046585f2d79c31ecb0b1585d543faaf0617430733873b4208b176d082035070230a538a5b95843f6e0a4f04e291964eb1e69590ae985cac3b661fb30ff982a2c2f16082b0f15826ac3f5616eb0569825e42bd6e8812844b9d84451e1fc7064d82b6dc6c2773f2ac779d86152a2601065385a9c3d4e0b1b064d85a6c11b617bb05e385d1c1776e3612c32965347489e3618400879b5dac208a3066182fb4163a435774307b5863cda1fff064187f7414ba165d7830a120540c1e5618400831c43cda1da3745085d243e920cc90f0085c042eda0aed0efb8ed94138a758f34ac8574c2e561db30fd987fcc2f160acb04e5820ac3c5616eb05698ad941a3217550af5a120412eedfa113008329c154e16a704d382c6c3e360c9b04cd8236c10b617470beda818411a2e8610f81bc18414c60bd50fea87cb4166a08d5066a858741a8216e90b9882e84ee021de10f688d9a410121e110b3b7a1863b4608a30546a21863e862a40f830c768c3e060d23053187cb41699a061863887f45b902770105848f203bf431da3114588a3c178e0b1b065385e9d8f4208a34bd0c2c0c3e065fe179d071e863b460ba305a187d0c14c61de30af182d9416fa73c111f97ce8617460bc70be382c6c3e360ca70ed38578c137a1ea538e88c22b3b43cda176d0c27ddd1420c4ee6d0c2034614a40a4fad0c20043cda0855052a8275c3b3e09c52a4a82b3457121715054a82e559101a9a18400879b5fb02af2177508215418aa0a5504eb8327c2d3e080d1852902957702099ef750efc856d42cea18beb85bddd142084edb50c2034614a08010f36902952542174906648295c3bee758f34ac8574c2e56098b0b7582b4c2bd6d480c950c768dd9420d57051b9e9fc2d0648896e50c574c11563234f650fa2843cda0a4f0b419d63d3d0269590ae985cac1516098b04d585bac15a608a30af5bd603d1430bb97b409e5fc19a609d30be982b4c2ba61fd30b95b028617d615ab1837b7a037e4309f7041b8313dad02797ed790c79b42fee1d9f0b278c9fcbcfe172b045582b4c2ba616ab244482a0c4fcddb2184008320415020a610b30879841ae208670b338279c2fce17170b0b96b7d23020d66de90c35143b5e9d218bfaa94850401ad218fff8214415ae09370f9b82adc136e9180f290f8404e429a521845d8ed14d8898521845d82aed72430b1b064d8329c3f8e26010bfa9274312431fff069f7c48618e20ba341e087fc42c4a1e25049285ddc11de0c1f058f827c43ec6ba8104a9827bc119a09230bfaad0841a36171b0f4d82c6c3e36099b045d8281c178e16870f238231c2ddeec21046a858742b5a1ec504cc8277415ba15fd0b5a826b419e9ec21859a877142b32099904ee891c3684316ef0f62822c41002a9012052877bc8cb268395fe08ce5c2b3261575500824a42e52092f0b6783504d6921e2134ac8bf142e829400dfe0c22ec19760b1b0f8d82bec1a8e1e270bbdbaa041a82a3c1061a82cd4144608d50b0e825f57201dbc186a282ebc48aa3397045d832ec16361f1b057d85ded3502a3c185b485cc42f0983c1863882e8dfb020bcd0be687f34105a1ff705cf87efc12fe0d634e808248c12a608cd0458bc703f3830b070b8382c6c3e360a8706a3832ec2c0e3028f8e0c7715dd8209dee8e0c5af4173a1db4f0e0c25f419e9a1c199cb85ca44f6e0b4706a087c6c3d4251e6f760c79b42c7e080d59c0832fcd072758f34ac8574c2e561f2b0ed982a2c1316178b05658272c10561e2b04d585bac15a61ed30b39857ac1836081b7e20a650417da1e1d0641b230417aa084d0526be0042e4616e50af283514123a0a6f2470a080444a608bb0fde82c6c150e0cf4e460c768d9c82fd410b72857941a8aa141053785da5040208bb065d82aec16361f1b064d82a1c2ef60a270fe38350d16820a630fa187cb4169a1e930fe887ef417fa1715196a85b7419e98b41851682a34182617510b9e87cf42ffa17cf054a8d60bfa8308010f368768dd10208a3048e85c74189a16c30fa1835e414c6d481051692384151af9418ef299ffcd91208d0cca0c79b43f3a0cc350a0ba2041146165d0b41825e50902c140d0a0c351582830a6f4100891541976161d0f8d85af411aa4bd0e720c79b41aaa0b0d0f06a290417da1755066182d0411460d450537aa40504020b35045d830d46c498a418f368768c12da0b1d0f8e8ecac2e4615e50fa18fa53f88308010f36ae1041aaa844165c087c0c145a088d04e085d5412da0b1d0f8e9e1247655844185eaaa4041669b8418f36aee0540820bed06618297412ba0ca30b9185b943e062d931129681063cda1da304b68320d8f020c8d05318b6043e8617717c00825342fca1745051899ffc8b3e1fd4e3c0c28b42cda31113e806ee06d2b2172b0569857acd12acb818ed18298c3e862060d9c0c2b3460321f55297278e063c56164cd1c0c77156301c3818f62ac603070321153d697f6063b8a9181056fab60544020c3ed6c0c58343fea8d81b384a9603eb0316c30661835e417da171d6a40696079a024bcd172789edc8b3238aeecc0c351418de4bcd3cf36a6062d061725045185b0c8311b181b38492f34a1b191818ee298364e1b1a1818ed187ffc11b217590ff1822f3bd0378df055167a06a2b215d30b758328cc6fe0aa2fb40c33ac758a67f8eb40c334c13a60ad30ae985cac12e630b4fd40d9f34ef11ba81bccf8227bb503799f05db66a061a82ea818b948bedb5503) (ReplayFast.packedGroup 6 0x165d042e85dc455a616730f3982b4c3da671210b8585cf41a721de10bf0826041682561b058d8281c160e084705e387bf4555a08d57938ca54c1669b2718af585fac15a61fd30b9582dcc72e58271ae90879b4b1421da2ee38c79b43b461dad05169f5fd5762e471048685c8c91420ceaf238c20043cda1da357d88298d80e20bed0f55826ac2b561ed30ae987f4c3d96162b0be985934805a8dd0e038c79b410fa1e930b0da0ec42ba61f5d71c06bec63cda1deb05f585fac3da615d30fe985c2c2c5609ab05b98593417da177104ae87d748639abb18f368768ded62165d042ea0ec43d260a6317548ee143bd583b1850d8786c3da60bd30f398222c863a1770e6d8f9ac419a616d304e985f4c15a61ed30ae987f4c2f96172b05d5833ac2c56097305f5856ad636279ff05276c6c63cda1da37440a7ac418daa0310f9682fb414c60cc35d8067ac63b5a0a2d7ee885dc4102298b0fb58c79b43ffe0bed1ff287f73cd6308b13cffaeac4149d86b1ee1882a453261bab18f368768db8621e910548a64c5a6621dad0516bbcc531627d7f52588298c14caacb105d582b4c2d5678ff15296b2c63cda1fff0feebf74410ba1e2b0f498574c2c35a4b18af5877ac15a61ed305d5858adfba198b18f368768c12daf8010b6187d0c14c62ea90ef5831943da61f730ef985c2c3cd64d7d2f7391a63de630ceb2f6882b4c3e860a6505d9859cc2ee615eb15299dadcda421fbd5d98facc43dfa09bd25077acc6178e1fc7058d8326c13b60adb503074cc63cda88014a98824742e3ab9317e98c768df002a0310fa185f2c10560ad30ae9857ac1a1654c10531654c63cda0bed06618297410baa8315c98c33acf7fa16eacc98e48c419460ceb057585bac15a61ed30ae9859cc2ee615f3058585aac2bd61dab0455b38c418da08ad2c68738c610021e6d0ed6828b4ba0217712f689a34454a609210632858c410fa09810534828e417da08c106608256419060a9cc918c7d0c1986bc31051697b44b7fe7d7ede18d7b447655dc31c6e88574c10561e2b0fd585bad48620aa306518320dc8631f033ebf690c63cda1fff43e8a80c43fba0cc3052e82175506308a30f8197485e0630c6d0b9582b4ca7a20a651129680c63cda1da37c008320c163a091d0fa185c34189a0c6d0b9587cac15a61ed30af58206c14c608a5060961f4610021da30ed6828b5fba2f8010fa18298c5d5215eb0ef58319410220ad30f69832cc3ee676e6fee8c79b43ffe1fdd3ebf829741146cdd18486859331ba308010b59825cc11e608ab05f58e5cc3b5a177134a082044edcdd9d18462ab344798abcd158e8a2746145ea0d104d76c7463b46a2d14e68bd804de72670d0b5587aac13560bdd056987b4c2ba61f8b0b95833ac3ee61e6b050d82fad15a2a0d1204fa40043b5a0a2d0bb89f5fc14c669410f4962b46584a900105169f604fafe53b9065268b4705a217573cff60b4741a21f5722ec6f3462b9ea0d10b9767346179ea0d104576b34619a609d30be982b4c2ba61fd3067582fac2b56306f6200613463cda0b8f0b67824bc118aa0d1066985f4c15a61fd30675856ac60de42f13d7868346798a464d2fe8966c460de1ddd18598574c2e6616b304b987c2c9a99b751d3a8a1d457502995105c769d473a0299510f2761d4756a2799f7680858bc8a3ed6811e626ad46124699510fa7be944189db351d6a887a5d46a2167976a868d47daa21dc57248835142dcedd51e408a9484862ded51cca882d9b5aa30ba37d28878f4127a0d3d065b8258d8aa2e9516ca8715462cf2915106a782315abc1d9519f8e8777b32a308c574507a5462c1a465948a89e5fc1a9e1dc570a88777b22a3167943287854640aa0bc70be387f1c16361f1b064d9e5fc1a360a870b838311c15760d4f12298d1c419aa0d410f50908430ca3797f06a77e94618e2b4910f2285f942dca15e50662823142e8a0d4556288794412a20b57046b859e5810215b105ca92abd902225f8d628f81442b2a16790fdc8bce4131e8451052782f447d5a084ec228da0e4cbce69590b9582b4c2ce617737b888338411222fc50bb8822b49af9e051c1e08563c109e714b3ac7952642ba609d30ed987fcc105609ab0b75b3684149e69590b9587cac15a61ed30b398302c2bd60c1b0485831ac10367da564088c295070250897748b9644451e0bc70be387f1c16361f1b064d826ec3b360adb3b9f85e643d1e794b6f4879646152a2601065387a9c1636169b0acd85eec178e0bbb70c8ac644b29a1e8ed8c8dc32c19b2f71105cc786463cda1fff0b9e824745aca0cbd6f48c263ce196f710f748c20043cda1da35e4882d4c4c020ca7058d82f1d952217230fa18330c14c60bed0516a290486ae0a8ce548c79b43b460b23064187c0c17da0a630fce87cb4bc82a0810f496f2463b46228f05e382c6c194e17a763d0a5e842e45b491d248ba28416aee4918b3cab4434923ad110b5c85a542cf21fb90458ba2845e72098f042782004f3fe0a4f341c9979cd2b2172b0569859cc2ee6f7110670822445f8a17710490822b45671f711932482e436e23758f34ac8574c2e5616eb0569857add101fb11ed90ab44416920ac90b6487b24139209670b2b8255c11ee0af704078303c2fda1fed0afba74442feaed10ce88dc3fc10eded11d29085a635a23f9110b2a8795419de1f9f0f4f85fd4153e0b350503ae4843c0df9118638a30441ac20b610fb082fc42fe20c670f3387f9c3e2e08f10f788785dd1420b670bfa8c294142e1ec56608858354a42c81136168266554220b530fa989804194e0aa7058d87c6c160e08470b439e29354230ba30ad68edc4451e0b1b0be382a1c2c8e0ca70f8d85c1c188e36a93afd826b43f2609350b7a730479b420d16c608c31c5c7c208510f28825442be21df10f2b8775c1a6ee8a105ab87f5c186e080d5008720461a8e1747058d8326c178e16a7130088a3b40231dc566d0858dd3fc217577180992db3fc3f301529091b442b3209990ad8857242b520b9511479a564eb1e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e21189082ee4798a15b133869bce42ea216ab0f5582b4c3da617cb067587b2c2c561fd55800ba1843b5a090d069185933a1530b530fa989804194e0aa7058d87c6c160e084705e385a1c3c8e15c74394820d412fa3cf5059a85ad419aaaac906a061ca62c3a5e415d94c2355e4e215fccd94e40a41a820b41066a82cd4106a161d0f0e85af5b0520cc36c9482df412eaf52913008329c16360b0704238331d0991f52985d188a3c552e57d1143285f1c2bc617c10f8d8784c57c1d9298f36857f4178e17c7041382c6c3e36169b0b9d826ec14f60ca7041d87eec2e0e0c47056385fec4c0284c906ba879d58452158f71148334c2da609d30ee9a382415a61ed30ae982f4c2cba0ceb05c582fac2d1608a3424085a0c12f1e2298400b70a41301c229b0cc96b6c788a16e1043a770a62b1e09e9461487b842d52277ec614ce9142f321e8f045c8263c2f4adc310bf0b71c5326288014a98760a63cdaf6b105f685aac13560ad30ae9833ac17d6e880c814c20043c420c35059a8355411aa161d0fce825f5bd9209816de489804194e0aa7058d87c6c178e16870f238571c79eabbc98b5aaab23b793228f05e387f1c16360c9b0fcd826ec14f60a870b238271c194e0adb55648c484156a16b50f5abc7242b1e16c32b9f8e9142f321e8f0670a6b24131edc310548a64c5ed62d3317c00876b4145a68d10592bbcc3e3930c7105d185ba42bba0ba10411824442bc608090ed29444bbd931da306698274d1c120ad30ae9bdac42f96172b067582fadf0021f434364c298c145a7d010626831b335930d110574822e355930c7105d1856b56b1216f50f50821242bba0b9304d670b2618e20ba3059a830d4106a0d410b11858742d7a84c906ba825d43cea0a493c16820248ea215e2c264c5ed4612617c10bce7632618e2ad490f28825441aa21df10fc085bc5aa12c8110ee2b032341931eb51cc170326133215995d0087ca42c3a09dd056eb8d24178e17c70fe382c6c3e360c9b06ad82a1c2c8e177b051382b6c3e220ba30ad685c4413ea15b104d6832542cc60d43060278d262bfa0bfd054a89804194e0b1b05bd8309c6e2a0c04d6a4c31c41746b5490416a8e036a930c7105d187c4522920d1b0b8d87a6d07021ec5058d87c6c13360bcd0be6822ec160e16870463a0e2322930c7105d1af924179ad5096408a16237c931ec5063882e8d049276d953248d2a5a60208bb0be682c6df382ff88d324c31c417460d4705a385d1c16361f1b064d822ec2d0e16a704cc856644c020d290be683504186a5956c124fce2540920d470ba382c6c1936165b045d8281c178e16a704cc8566587120c71066a83504ac6ac8490bfe87ed44c020af10af07212618e20ba350e085f34bc824bcd0fc982ff34093ff89058d822ec672dff89863882e8c150eb789046a833542c3a0d417dc4958d36f130c7105d1876d4176a16bd0b0eb6e25f713d5090be6ad623b71309990acc8d9c413ba1edd0be0ae403e7130b070b8382c6c3e360d47065d8ce5b871327b7059a60e262b32d1c15ac485873bb130c7105d1b5624179a1fcd065face0413bdb589841ab8703ab13ce8974c4be624109e1fd761c0616263d8a258efcc4f66259b420a4eecc4e8e059b421636f4c4c31c41ac20b610fb08345c142e1f55574485af4137ac189e4088aab42c3a08350b7aa7a26150e7b8f0b436ba26aea217b4e744c57a4614ae689050b82ee551125dccf344e0e0418e2a28906b087d841a2e1f550566834d590220835293c8587416a61f530b5e89593c5131df54ca868a2618e2c81174448794416a216370faa82b341a6a083505dc8587559a216bd15098250c2eae1f8d506882e1c3eae1f1b0be38b593d113c8895444eb3447989c889a4ec82ee4e296acd1558482cd4186a083506a0858742d7a0ba310c98a84c4c0234554e6882f1c2f8e4be7058d87c6c2c8609bb0b838311c48a615e30bcc835d43eca4438d584c200419aa0d410f1082604138a8d0905e797f4541a20bc92cd8833842ba60a0b0685829ac1732a180c684d0ffc3b7a0aa51e8e7542611763b45255779426187e0adf05669c8b5f501f909fec0aad4372131dc56c00764261772291914cf8cbbc758a094ac484de67c2f6df1098b618ac046672677ec884c2874e3fde10984e2ba804b65a2d3925847f826159216c90f6482724191eae098bf687fb53a218e0986698274c2fa60ad30ae987f4c19d60beb0ad5b1003f4131fff0b85879ac43fd9a098b95822ac15a615d30b55857ac2dd6693f1837b8403c4131df54e0485f3c195e1e4f0462b702759a2a0d0ce04c20043cda1fff6ce88bce4131e1f4f062782d5c109ecdb10b7285794198a174506a29e7fc2b1e0a4f69b8825b43c3a0c834478830b43b5a0a2d49f8857ac3bd60beb0bf582b4c3da615d30fe98782c19d61f730ef985c2c3cd609d305b985dc410224d7d04c0829a4eba20ce1069c82b6414fa091d0fa185c8b27e308010f368768c14c61f130fa1a2bc415a61e0b067585c8c123a171d056c8238419c21e910648bc7c43ce609730f698574c143609d30f49826043f7a1e212a757c7c618e20ba30bb882c253de21ed30fb98286c3d121e930fe89d44b3de308010b69826051ba25cc10f10828c42ba60af31d08878ac3fa60b4d048d82f543d261fbd27b58350419aa48eac578c200419a60bb30b3985dcc44a617710fde820449afa72cf04c0833841452f8f10b9182bac2dd61ed30ae98242d1ba20ad9759885cf43df9f8f18f368247415b2090b0f6982acd76621d90c478c79b5b6e2fb710fa187cb418da172b0f95822ac15a61ed30ae9857ac2b66090b0fe58206c2dd68a410b9182a34123a171d056c8338411a1fb718ed1ac9c414c5db718f9e8304c3fd6081b056987b4c2ce61f2b1cb974dc63cdadc716eb882c8c19867d7f05f689954a3fddd718f36a09c43bc61f0378b8831b42e5608ab05698574c17660b0b051585bac4b521723052e8597410ba0b4d069c85f847c91f1718b96822b5726217237b58820043cda) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x163f04f78785d27b30c377ec078f6619def5d90f4f70f661746add97890ad7642bea09e37334858fb5bb30c710af8830ddebb317f5688c6d76618e20ba37890857d5aab216250492833c413e20b630fb1827bd63b216eee4ecc768c14c628397d046c7663e221df5536c8566411760cbb055d87aec16361f1b064d8266c1a8e1707062387f1c1a0ee6d947ac85873cdb316bd5d9469b662b5a8f595480bfd641a8e0b47046382c6c3e36099b045d82dec160e084705e38309c3c8e1e9b04cc9855c165a09ad10c7856a41a8609290b67b93644f6ea1c10b5a82cd3c9b32d650497a0364cb360d550bbc8f324180a0baf0ba885b0c2f4ae0d90641b43663e06dc71413878367cf3208a3134aa326301b317c136887fd662c3ae55905948267411520b9d2acd8346b1eb31f9d04be820d42b5ad8290641b8d6411760abb0f5d82c6c1936099b05438591c3f8e0d0704d6857f4166a16b5067a78d66133215a906b485da4125e0baf0b6185e9411460ceb0569859cc1b16a881064275567ccd28d81056f79566539227c8d2acc2b242d9208f706078243c2beec95942909711352b31f0317c972566159216c90f648272412ce0957047b8303c121eae08c0acc5ae42b2a1d95044a85a542cf20c790fdca596410ee1e77522c829db2cb3c6590fc782d9d54b1c659b88aa696554b20ce7506887d9b34b309cf506882cbb54b3b2590ee787cbd48b20c4ed92ce89641a9e082f522c85abb44b3dc5905c7af165f8b3080d04276f167c412b750ee2cdc45579a2080d5ba8a1345c4118c5985d5833ac2c56097305f5856ad6361a459b88aa834388b30ba30fff83074143a1ffd0b018780c1a0608e3067182b8c172e1f970edb87c3c16be0cff0aff9c7fd6f321f4f388a85cfd2f3216b9063c87ee513a1b7998b3c85cfd2f3317f559cc79e66145a08a51f0882a330f331e6d0ed18320c3e060d237b588298c10ba45410f9687a4b6733899905ca832543d2a26e104ed8776c16360c9b045d82dec140e0bc7044d85ff417fa1dbd0517876e50b3215bf205287f7b0b33e9990fa787f7ccade09b118517a666e22aa0d10fbe826bb13331fdf04e2ac2642bd288990adfada65b0d20ceb0569859cc19160d8b0bbc825e5b6320d6f0b61ba2636d3317796d8c835bc3cda1da30b61a926419061f037b588597519320ad30b9582eac19d6ec990531877ac17d617eb0f698574c3fa60b8b054582dcd3131ec998f968219559620c6cc64cc768c19160d8b0af5825e4db1e1704d24cc228c19d60ad30b398322c1b16989984bcba2662ee21fa52b73722665d523972c44cd0294159a3b68d84cc7d3d56a2e289578cab34460de16ab0569b00042e56dda910d6856fb5e330bb90fefab34590d23cc52326828bc154a371cd38cc7914118a0d450fa7835bdb63383194c8cb74641a36171b0b8a82a5416361f1b05bd85bec180a786f042260c6616d217313ff38d1c3ba339919068d85c6c11360b1b0f8d8326c11b60b7b0afd85bec3bb626e13668878541aca3a1127e86646679920d41065d857442e521f1b0bbd82813a23308010f36aa7a42e921f490464833243cce1e57067b87fdc2eda96190f22823141a8ae3690fdb658662dee83817d888c294a112c8114f449b0b547021fb71db29c52d9b421df7685488a3c178e17c70fe38209c16361f1b064d85a6c3f360a3b04dd829ec3cf6164704e38789c194e17a7041d85dec2e0e0c47056382b6c2ff69de95a4082a458fd20cd5046a824d41a82161d04beaab24156a1eb504e29dcfc6242179978e4a6b2412ee16770b618ac042f4a1f0b111c85c138fd30b356a74820d4186a161d06a085af5099209750f3a835d584520b790b1182e8c97ce1ea90ae88590c3ff273c10af1677a617e617f3040582b4c3da60bd30b398362c2bd6090b063587bad090209770b629dcfc18ee442b50c06a7a610021e6d547487e5410aa0a550ff38775c173ef8e9064fa0e04e29630a566d08267ca112c81168549b0b4451e0bc70be38209c16361f1b0b4d828ec3c4e0ca7041d85c1c188e0ac70bfdb8ba419aa0d4104e28ee83c5d3c4e9041a830d42c3a0d410b5ea13243cea0d756a74b08a42f5e7155058192f9ba9d309150f8a85b143d62c2c8e274c327c614a0b34fc74c7914118a0d450bc7a74842f5da8e9ffb4859543caa1f9f054f9a47c4c020ca7058d8281c166980e985168b853fed30c7105d1b99a43c8a17e50b7285794198a08c506a2b0da596d20bcd0be6820b4112e0b3705378277d4282820129b7ad62396d30c7171b48358416c21f6163348285bc6d3b1816ea88235b86d30b6705ab8793c2b1ead690527b3684109dad698b068213d0702714b7c84877d4614a50896408a7a25a152228f05e387f1c16360c9b0fcd826ec2c8e09c7065382b6cee7e1e8f0bcc9e52c131e96690b0e825f4106a0b35066a8350555921731055aa8325e39196698f0eb4dc3ccd3dd890b06a49a38cd3c8114f44ba9a42c3a16bd046aaba23d4d3097d30526a9a6e22af6014d04b8a25a4d1b269862685c33a4d3dda94ca8649a7e0d209df5a34acd4384d31e6d06698274c2fa60ad30ae987f4c19d60beb0ad5b94841545b469c234857a4e22af6014d04877d5bb518469850b87f5d4702084eec34c328c15460cc30641b60a390d30bb91e6299c33e0d30c717d88a1ea41ac20b610fb085fc4614ac8113616a3ea4106a09350b0e85af55d118fa9859a823542c3ac18904be826f42dea2fa91e7a61ea7b192cba90f279c455ec029a09063ab76a3975330a541c08271411620c7564089422513520b57388abd8053412dda9bd3f82ee4798a670d379c8777417bab0010b5587aad0d521dad051682b4c3da67d7f067587b2c2c5608a30feab37431353080138a5a6ca4e22af6014d04b42a4451e0bc70fe382c6c19360ca7056da4aa42c3a1e1d046a82cd4186a0d4105a082604f4fe86a985dc8f314ce1a6f39580087aac3b5a1ed30bb88cf143ee6694126be64aa63f3a0835349f82cd42ba60d55066a82fac1a82) (ReplayFast.packedGroup 6 0x1da324bf8298c3b5a1f4305329677c15a60bb30b65828ac44a60931043e87f541699b5458b0ba0e0590227c7f1852b42a38a8b08010f3687ffd430a1f95042a8315414aa1fe70eeb82bdc11de0b9f062f8797c12020b6d0676a7e14168654950afa8768d7f0a6a950fa185b0c2f5e94450f8191c5414c60ad30ef585f2c3da617b30b15a3e142d720d150fdc998d41a5e1df5054892c543b5a2ea90f2687c243fa2c9d90ad48cb54148a0b1b0b7d8236c3e3615db5030651163ffe169f688c85ae42cf20c79331a85e3c3d9e1e91402282b4c13661e0b0be5821ac2e1a28b30516822f46e0180458b39935fc8e29bf858b6285b0c2f5d9f85aa4a857d4193e09c57bc263e17a232169efbc2daa55770a08a3067582bac15a61ed3238a87f2cb929bb858fff82c0c3e06206105698782c2f960bab0435833ac19461fdd0b4f822f5a23216b90aca87654112a0c790fdc957543d9e0d2f054887a4410321619056c82b94ba424b150b26830b42c561e2b0f698574c3ce61deb0f85834e43f7a4d552507686163ffecc390acb85adc161e1e1f04af829fc11fe1fff069fb78e4169e1dc54a829a0e5c10aba850451be0059509ba85867585bac15a615d30b39b6783950b1e6d0ed187ffc3e0616832a6c82b4c17661673051585aac2bd60c1b6cf082fb414c615d30b758328c10ba165d052e82f7c63d68c9905fa859b43e5af061781887a4c3d5e1ee51b0385ee5180adc812525830bbc10beb057218879b43b46a7050536859b419260a2d151a8298c15a60beb06758574c154609ab1d4b69c163cda172b045582b4c2ba616ab0b75980b3d60b08010f368320dea0a0a2d0b3687cac11561ed30ae9856cc3f96081b0b7582a8c163a091d0546a03a45ecaf940fa82c768cd2b21f4318fc654162bea1fff05ef820043cda1da30fff877d51772e4050ef2856441372169104c8876e43d5e0c2f4602833ac15d616eb056987b4c2ba60cd30b3985dcc191616ab0b35857ac10661ef30f45822ad380a4d7f0531b4fe43e5a167d0636825b412ba5d01103085dc42c620a310486834343c1a0d7904c0833e465699c058ed187d0cff9af40505316301798f2d868fa02d27fc15a616730af5ad3e3c80b1da3577cb09a5b0d20ceb057585bac15a61ed30ae9859cc2ee615f3060582c2c19160a2b0b35857ac12161e8b0425831ac2d660b4b0455b53e43cda1da361fc825b517f281390ecc935fc14c61f2d22a085dc4ed6e081126be829a4e6118bf98fff859f49afed3f98ed18298c3e5a4541112970fe610021e6d0ed1b60a503f20b9926bf8298c3e5a454106368585444a6095d0bb888184169a17090486834342c620a3106bc8260523f20ca5181282be42d821d90c8fcc200419c2a18104608764303f34d7f0ed18298c3e5a4541043e8894b5df31e6d6b3cb93e419d60ad30b3985dcc2cd615eb5a7cb6be5ed62085d709c76be618e21e6d0ed187ffc12da4d7f053187cb48a8222530b3e85dc4ed6e0b0904b7a0804117616bb058d85a6c13b616db36a58202369f31da36a7cc7d0c9afe0a62f27cc79b43ffead790617b7de418ba16c37b58825bd72f21eaf0f348266411761ebb058d8266c13760a7b06a38341c2f325096efbcc7ffc1146f801058187c0ded621f9d5480bf5e43d5eaa015d008587411760cbb046a87ca416361f1b059a8346c13760a7b0f3d85dec186a179906a09425c2ba263ccfebcff8e414ca0c6517549748418d9ad798fffb31e43d5eb9797b5887e7412520aa50acc8d6d4117617bd198a6e5e63cda1da30641be004163a1f4360bc859cc16e60ad30fe985f2c2fd686c8e0bcc768c9afe0a630af5877ac15a61ed30be582eac2c569eb15934831b3acf31fff0b9587cac11560ad30f698574c2ce60c0b0515859ac2bd60c1b0fe587eac2dd6efb906178766598f21eaf763cbdac5f0021f432f738f94bd8f31e6d042e8f94b98f31e6d1900822ec19761ebb058d87c6c13360d1b06a38271c158e0d07503cbdac43f3a0c5d0b0eb9564114608d50bde82c0c2f39a0798f0ebe0042c3a0b43041a835a419fa15dcf7dcc768d5772409f6bdcbe00510c2a030ebdcc79b43b46f6b1062e8297411461f0378308298c3e5a60b50f496aee63cdaf9b90ed162ee63cda1da30fff85ae42b2a0d15044a821e42f720c2f0f57a04e5b372172b0f95822ac15a61ed30ae9859cc145615eb0fe587eac2dd6f9b9cf58a80c5ad71d9b9f0dc8334c2da609d30be982b4c3da615d30fe985f2d18b1e1b98f368768db8620a910f48b1ae42ce60b73056987f4c2f960ceb0bf5acae5ad73f6b1062ebf8e552b208a2e35cc79b5a972e2b9056985f2d6572f6b1062ebf8e414ca0c65644c6cae740621dad0516a62c3c5731e6d0ed185dcc2bd60c1b43cc8228c18ba1f437b588298c2e3a091d0516bf4c3a9731e6d067582bac15a61ed305d985dcc2bd60c1b0485a8ce411b616db058d85a6c13b60a870b238351c120eff39689cbdac3fe730c710f368768c2b5a1e1d0b8e824742c3a0ad9041a82b94114a0b352c688f61c14c66d210584831b43e261f430f4987f44101209ad061687ef4a2261eb5067a68ce63cda1fff589cbdac42e3a091d056c82b94114a58d11ec39dadcda420b0904b787f4540c215b104ed8576c74220b1b0f8d82da4117616fb0bc287be43d31b1398f36b44e610ba0c5d709ccc7ac72e5a1398f4c85a15d5018139e134a1ac3fc7308a37c00b4363bc7371157b00a6545c5120bb91e629dd043bba306f05ee9a4fc2d5615d305698312c1696096b05f58586c19d61da30fffac0043b5a0a2d0bb89f5fc14c61665045187a4c2c2a16830486859f5c8e20ca4e61ce05654ab2f839421cb90e554d20c4ef21cc5fd551d2aa6905c7610e754d20d4efc1cc2e8c2bd2fbd9040e878f4127a0d3d0b7187a5c196e0963049f877150072080d0eef600e63bbe15fd05e385f1c3f8e0b1b0f8d8326c1a360a870b838311c15761e073dbd8914cc22e0998fdecc31c5c7b28bd90ee2b0f6417e2e6690f0b62f662fea))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd6d0476827fdfa022e35067582bac2dd60ad30f698574c19a616730b65828ac2b660ccb0fe5a4655932ae9950b3caa653d32b83c154cacf3142e9dc995e8caa0f042e9e0bb93f92746562d7267f8c8cac57d51d2a174f1e628834c10021df5674a830042eaa1779145973a563faab800c74ac59e43d8ab181059f75a5610021e6d0fffb7454169217490fa48232419920a670f338795c2eee0cf70ffb8283c2c1e0d0f0bb682bb559020923664a87edc2cf283c10afaa586413edcc958af4b8255212a15f505dc877d46a4609f7688c82fcc2fe60c790fdc82b4c3da60c770b3bb9c5412160c6b0648a8603212b72493ac7782578e2a15f505dc877d415221e9104fbb446418f21fb9063b859ddce2a0ad30f05821ad4301e7158585859ace611c715db889a5643c32172b0f95b8f8415a61ed3063c87ee42ce60b0b0485831ac18ee167750c0822442ee20c65051c774563ffee0e55580b38556a2a1dff0be2aaa036a2b8115056485b2412ae08f7057b8303c3c1e090f0b479712c2bee17f5488a857a5fc1216b933cfa3853222b08770b3c82f15822b6c45054c6045775029d013abf87fd418ea8e14f70afb405e24208cee70ac599ccafd8e1584e2afb957a0273ff32bf9e67dd9028909066fa0794119e1f3f3abfa4f942d7215950eca83454112a0c790fdc858bc2b5e451f2ab78f3156ea216d304e985f4c15221ed30ae987f4c2f661f730b85825cc17d615ab580a8276c3bb60b1b064d82f1c2e8ee92553f2b7294c1c9b015c5f2a9f9597ca1da305d182b94114ab1e50531974842ee276b7046d87c4c3d120b1b0af1bacc41a8e09bd307269f963cda1da30f0e82fb42f52cbe5057282294fe420d38e5f2cc7847b098be5865382c6c11b631e158f264f9707020bb97ef28c2959022d0a8fef2c8a2c451e1fc7064d82b6c1162714b3b9f858bc8a3e3cc5066985b4c13a64659056987b4c2ba60a910b9585ecc3ee6097305f59150563cb3d850452974842ee22f59503087a2303cb167958c087cfb7dcb0ac90b64827242cce0957057b8783c121e08410b479712c2beefae50b3ca94841531fae58f368768c3ffe08777f0482ee42b2a0c790fdc87bdc14ee1e77228f8f31419a616d30ee9919643d9a0ad30f6982f4c15221e910f058252c2e160b8b0f3585a2d11ca09792073835dc2f4a1da91f8085c141126651ec472c5c94cf1e6ff70fec82f6455a5e0e58f368768c3ffe09234a6287bb4107a0c3d051e858f4192e1697045b8783c183e0a5f0fdf87dfc3c7ebb657db2c59e5fb01bb6584a7a00942d7215950eca83454112a16950f3c831e43f720aaf0aef82035c0ca0d4705a385d1c3e8e08c72d9682c6c3e360c9b0b4d8266c2cb608db0fed834ec16f60a0705838211c178e0c270ad38216c2c761fa70eed85a9c1af61e9b69328360419aa15d1059a856c4106ace650b5ea60939ccbaa650b7e8dc54bc82160506029effc16f2098532608314c1a12172d1f29830b49641aa658f7e825d4612617b53dff85813a4cb0c7105d183504186a0b35046a826a588ca1ed10b5882024c6a20a4905d087ab42bc609bd5c3287bf43c265f50e232c56c43ff2173105bc6e19618e217131bd3830b41a5a16b1040498d4416120a490b96913b3c0cb0ba37492b7295974a0d41068d8226c16360c9b0b2d8281c160e0bc70ad385a9c3dfa35530af1825f42c3a08d5059a8f54c12ea0d2d0af085ed3974b0c7105d1830d5334a097d05be8587411aa0b3505038581c16361f1b04ed828ec194e1e5b0b838311c3b4e15e31ea9834b42bc275fb040485dd416ea0d3105246669617461efd05e385f1c3f8e2c8f058d87c6c19361f9b04ed879ec150e164704e38329c1676177b05138781c166a08d50b0e826a5c64a0ab50f5aaaa942cc60d430b02820142d62f1c905bc6aa9618e20ba30af18c9049aaa511378e482c0c1012166f058485b0cb1a208a2ee52c2e8c2dfa16bd04de85874106aa8a50af193dac194e0aa706a082c6c3e360a070b438791c2b8ebbc9059a6a297064a6c2d059a85ad5014a3715061382c6c1a36e32506a0602976e4a0d41068d85c6c16361f1b1bd385a1c74221ead5ac46dc9618e2e325058d8de9c3da216b16592820242bb61f1b0b438791c2b8eaac8e592c7ab412220cf505248261c2d36093af192c2a1c2c8e09c7556460c9618e20a070b0382c6c3e360d1b04ed828ec3cf60b3b0bbd8289c1a8209a91b8a85814100a1ed105bc8202412225320f492c360419aa15d179128281c2c0e1e07048382c6c3e360c9b0b4d879ec138e0ca70bbd8289c3f8e16db0ad8ae8946e2a16bd06028587416f21685041a826145f4dba2585d187bf46aa6097d0af1858742c863a38f912c2e8c74260b35041a858742d7ab025058d8789c194e17a74c1285f1c97ce1f1b0b218766c2e0e0c470af18914c2c420b7d1b09879d41aea16e12d6d6609617461efd1aa9825d42bc616432ff36c096160e0847066382f1d099209750f7e60096138a15df41c0820341772714b063882e8c614ac8112844b42a53d12228f05e385f1c3f8e0827058d87c6c1936169b0f3d8329c2f4e1d9b041d82cec2ef61707056d85fecee7e1fcf40e282c0d738a1ea50b528578c10121ead72e2835041222561af2e2c3354742615d10ad89cd041409b9c58bcaa27141a820cd51d09857442c0989c5863883604186a0b351890823542b6209a93da06071618e2fac50bca82e95058a0d41061a82cd4624208d50ad8858743da2097d0404831243f1209f4fd62c2e8c164a1ea50af182df4e7820b430451833ac15d60ad30f698334c121670cb066c60b1610020b4130cc859bc2d8608a3067582b4c19a60d8b04c08cd2c70ad94c58458a1313c98b16410f4bbfda43c2d84c5840087ffd8a8a0a810530859843cc2096104338599c13ce17e70b8b82a5c132e0a010680859c59e8a16172d6f8359c2cf29180e7a2c57d4138a1da3060bad5142d721679063c87ee41ace17670473877d4fdbe7a7f7884b4d142f460a2d3c5f9aafba68b) (ReplayFast.packedGroup 6 0x757f7f06831e4798a5c64ff06c7cfc101a3cc53af1678363ffe15ff0b5b8787c12be0a7f5e066d8363ffe15f57506827fc2bfe0ab70b5b8787c3cbe095f053fa0833d41b91096d409e67d3a0289097e80bb20575020cdf6e06688363ffe73ff047f608363ffedc0d5e06d767c3bfddc0dbccfa0c047b0af40d0467bd1543e7df40d841fb903418f296550b1779036798a5496d206c768c3ffec7f50fe282094184a1ee70af38335c2dae0b770fbb85dbc3ede0bef0ff78207c2c3e091f068fa9fd43c92f7f56c848763c2cf291810f777dfd63c8a08c50f778763c2cf2bd20d3fac7925f901c7f58ed187ffdbdea09cd0ae687734162e1f170f1b834dc2fee080f0bf78767c2f3e0bbf0bdf831fc2cfe1e7f7cfaa17d43c920c6d0b95822ac15a615d3066985aac3fe616eb0f62bfbd30beb1e4941807e7d63c928301063685cac11560ad30ae98334c2d561ff30b75a87d42fea0a3ed0fac28fdfdea167958c07fbd62c9e276534ff77bd63ffee6550f2285f943fca16e50af2bc4d42bfe15970b5b82c3c3c3e095f053f823fc1a7eaa810fff8248c118a0d4505a7825bd956a15950eca83454112a5c970bdc821e4b0ce0bf54fda831c5f2ea0d1b0b8d8226c3d360b1b0f8d8326c1336159b0b2d87f6c11760b7b050382c1c108e0cc705ad858ec2df616870f238571c3bb616a704639b0b502ea8b750ad882cc42e62080955ba87ca41132161d041a82cd5f6ea08fd354c7edd6174615e32e8b834b43d6a0d08d5bac7a642d0a1ff8c5bac31c4174616b10f689cd441012f5750af1b35d43d3217690b0e82354177a16430bce735d63df2089935457d5d6a642c575046a858742ed208230522715d6166a0d753afd7e5d618e2ea753116a71d53cea817506a085cc42b621ed1635a8202418b609113ee694c8302eb0c71066a857442e52b734cf3ac566c3b360b9b0bcd82c6c3e360c9b0b4d82bec1a8e17a7065d8581c3e0e0a47047d8589d9b69ea7584ed8576c16361f1b045d82dec2df6fc750ad885cc41a821729509c7f1d62ba20d4105b4be1d338eb622d6c3a856c42ba2c6b506a087e6c14b60b69058d85a6c11761efb7c3ac7a643df2a3c0ec3ac31c4174616b1059885cc410120d410b70833542e5216210acd82e6c16360c9b0653830eca4299fb5863882e8c11b60cdb0b6d82c6c3e36169b068d87e6c13b60afb05438591c1a8e1e27065385e9c1076177b0b838311c144e16bb04839b0b58d6acdb50af1a26d4166217310404835041a5a5e1ce6daf96d41a820b69639a87a641046e558f2dac33542e52ea81739a82cd43d3237151849825d43cea1e850629626d6174615e340da8350419aae735059a8590c4ed181b58638856b4186a0b69639a82cd417420c23048882374101209ad067a834b43d6a5112e35ac31c42d621ed10ae8820241a820911061a91ffb956b0c7105d187ffc17bea90105fabecd42e2a0a9505caa0804c92e08bb065d82aec2d760b1b0f8d8326c2d360d1b0fcd8276c15f60d4704e38766c2ef60bfb0b6da02d42bc60a13739a835042e620c3505b49dc0417421ed128a8602d618e20ba329ff8564d8e6a893506a0b956419aa15d15b9ac56c42c420b31285a79cd62ba217290b0271cd62e620b6905227ecd618e20ba341009925c11760cbb055d85aec16361f1b064d85a6c1a3609db051d820ec17f616db1370a14d42bc61ea50bca8359410121ed10696856c41a1217310b70835030a6b0c7105b285e542d4a0809299082e241222ec00c49ac5da46a05f13585d1a38d4183a0a1d0b018780c1a060ce3057187e5c3b6e71ff046287d3c2cf2a718c71ac2e8d246a09e30b8b8225c126e0b37060787e7c3f7e087f04bfa7404124608c50b1f8793c2cf2f1210afab4463246bd55561aaa90d4107a0c970b4b85cdc116e0c1f052f85bfc118a0d450f1f8253c2cf2f1210afab8da3486b843505dbba0d3086b08c5741a8319c2baeef95041b7a0d618e20ba367ea858943c4a09250ef387b5c19de0a1f5d40823141a8a0b8f05d7859e5040221956de073f5715aa0bff5580ab2059c2a1eff046f8337c2f6eead50af482d14128a1f453abf87fd553aa1d95063c87ee42c5e15af3a6d8f3142fd20c1943a88334c2da609d30f4882a4415a61ed30ae98782c2e5617b30fb985c2c12e60beb056c834e42e7a1fbd4d6a87bf353abb1d53acb8f314a02a1f3ed8eac7cfce296838164088c295a152228f0fe38326c15b6773f0b179d36c798a0a91066985b4c13a60ad30f698574c2e5617b30fb9825cc17d69ad5f5989b91bd5ab08cf770a857d503c98ad584628351505aa17970adb85d7c15fefb650ba760b5719aa0a61043385f9d39ab0a9706b3859e523021616c66ae2354103a1e97065b8353c3cde16790eef87fd440aa0bc70fe382c6c19360d1b055d8f32311ab9f55486a859e5f8b20c4ec86ac5fd5fea9e0d58f338795c19ee83c10fdb7fd563c2e1e9f49ec8313b3eabb75553aa8799c3cae0cf77db287edb6eab1f950ff38775df6ca178ed3aaf2d542b2a1d95044a859e418f21fb90fc782d9d78b1cb55e88cb9315c7b20c4f056f830dcc1b227576cc070d56159216c9047b8243c2d1e15f70462821dc2cf21ef70406a94841931d55584918234d5602ac81670a9e67c159216c904e48595c12ae08f7057b8783c121e088f042087bdc2bee080d0afbb39542b2a1679043b825141aee1ecd39b373957822afe08c72ac59e418f20877053ba5956798a451ef32ac792410021fff4bca85a043d0208510628829442ca20c670b2b82b5c2bae09370b9b87cdc156e1eb704db858041602da816fca857d4106eb45506abbd1562cf2a380da2ac77d4f4fef0557440833ac15d60ad30f6985b2c14560ccb0fe5979bc3b5a616f24bf7c1563bba306f05ee85aac3d560ad30f698232c2f960ceb5e7077e56106ecf9577cac355c2cf2ad20e7cae68242cda0a6d05169e9fcb80197958f368768c3ffec4596b4a857b43bda080306018280c18c61d970bcb856dc111e0b1f0baf825fc15fe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x828d5ae687b8c3d2ec2ccdae6e7b342bd2b70d4a468254d249af1cd616687b5c3bde16ef6f4682ee418f21fb942687c73618e2924d05f88285c3c2e8c8d0b5c831e43f721f675f268339b3d9b0c714926aeb342cf296cd05f88285d191a1e16cb66edc35249ac2cd0f6b877bdbd1a16eedd66edc35249a084f05b382e3c16aed04d05277cb3617461fff067182b8c3f2e15ff6166edc35b19a0ac90b64b733617ee15f70f7bb5335699a5c451c9290293699b6aff043b75337291a16b90b3c831e43f720877053bb0d343cedd8cd85d1adc35291aca4d6da68580c3c060d030471856fc2e7eaf4d0b5c859e418f21fb90fa7828bd869a09aed7a6c7f7d249a0acd0406b9d343b8a2d39205279d37291a0953492687d3c118a08cd59cc76d37fa9acb4d0eefadc347e39cb4dca4685ae42cf20c790fdc8353c105e16af61a6c2314119abe4cfea6eb53415beb70d4926bb134187dad4ddb86a523412a6924d64a6bb134101aa94d0527823141772c28d4646ab34418f21fb94e686a537249af454e4a6e79342d721679063c87ee4109e948d04628573c2e5ec28d5f26e523412a6dc08cf26e52358c9a08c54a468254d2c9a15f56146ba2832c9b948d04918254d5499c64dca468248c12a6924d0427a0f042beaaa4d8466b4463949bb70d0b1b87f5d6e1a0acd11d2649376e1a16550f2a8205c17ae0cef0fcf8567dde020a9ef626c768da09a0825061287b9c19ae0b770bb787fbc123ef84d0f24ba133f09b948d0f228231579021d8ef426e5234119a948d04a9a9c05b2121d8ee826f81342d2aa200f026c79b57f1a09ed064b85cdd0b19bf8d8f24b3b858b1acf8d66d08585b9f1b08010f36b66342e921f490464833242e1e176d4dc687eddc1aa15f55c8466e37291a08c50ffaa52341246095304fb823352c31938d8fffadc3410a20c670b2b82b5c2bae09370f9b82adc136e0a3752c685a54106e17d704069e7fbcb1b167952c6c5f5d8b1bcda1041b61637b31a0c1f66d0878fbb31ba18d04778767c1abe1e494a468248c12a6169f04068233553d1a18dc0c685fbd9dc1818def4682c7d9b420b3eef46e4a34101a968d0566bda34e296e108fb46c2e3c3b8aa901205265a362bd21e494a46b368417720acd04668271417a2948d04a98b23c5d5a0b9528278b91509a1928d8ffaadc3413dee508e146c23352919828d863882e8d6e1a0bcd0fe6832fc13beb3810b1f632376e1a948d04a982035bb11948d8fffadc35d11a16b70587829fc3d7e1dff0f24b0c03d11bff0d6e80adc34d73e1dbf0bff87bfc113e0cdf0bdb820fc18aec700ff86edc34159209c90b4782fdcb8961ef7056685f14b4cdb70d8b0687d343ffea40d05298254c13ca0be5040a83054142aab015640b3855f902950d0b2b8255c11ee0af704078303c3c1e090f05878223c191e168f1ec2a3955fc120bc52c6f87b343ded950d8fffa88350a1abd010fbf614376c1a9e0d4884b6a04f33e83014e80a2425fa02ec813acb8337ddc2a) (ReplayFast.packedGroup 4 0x1291a08cd0fffadc35795a0b490f338795c16ee17770ffb8583c1a1e1f0f0efba80b42dedbcad8fffadc35095a1fe70eeb82bdc2ede08ef05cf8317c3cbe0b5f04cfa80b4193d84ad8fffadc35415a1fc50af385b5c3eee0bef040f8587c1a3e15ef4926bb13415dda0ad8fffadc35291a924d5996827fc2bfe15970b5b82c3c3c3e0c7f053f87dfc11fe1ebf621687914118a0d45449082d3c12de0bdf560082b343eaa159563e66ccb76e1a828d7696820f42d2e08b70f078307c19fe0abf50168577bda5bb70d629687ff42f2e15b7044782c7c15fe09bf501685f7b8a5bb70d789687c5c1a6e080f0bf785efc3cfe08bf501687b7be25ba62d5b86a52356c5a09e7056b87b5c11ee0a1f0b8f877bd885a08c505c7859e5249ad98d0b776d8b7f45a0b9704db879258599a62d863882fc43f2efa2dca468248c12a6c42d0ff282315045a0a4105308319c3d2e0b670f0b859e42feaa8e8c116e4935685a9c2d0433a7353385bb70d4926b0b343e6e0a3772c68355b685bb70d056485b242cce16576e66710b63c921fff5b86a4e35805a0a6104338599c13ce1717054b8265c172e0917060ba80b7249ad04ce016c7ffde59aafcd04b3823dc181ec2cd05876bf363ffeb70d76e68565c2d6e1e1f053f87afd0f9a0bdee3e6ceda5179987cd8fffa4935e79a0d3f0faa82b343b8a2d3945e6c2fd41169f3cd8fffa523412a60b4f0566a24843eaae8a10afaa49345d3e09c5169c7b7361746))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 13 ||| pos 14 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 113 ||| pos 116 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 13 ||| pos 14 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 113 ||| pos 116) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 13 ||| pos 14 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 113 ||| pos 116)) (b8 : f 8 = true) (b13 : f 13 = true) (b14 : f 14 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b38 : f 38 = false) (b43 : f 43 = true) (b48 : f 48 = true) (b65 : f 65 = true) (b68 : f 68 = false) (b76 : f 76 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b107 : f 107 = false) (b113 : f 113 = true) (b116 : f 116 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 27, 28, 65, 72, 76, 87, 97, 131, 136, 153, 181, 193, 207, 214, 227, 232] := by
    by_contra hno
    have : (neg 8 ||| neg 13 ||| pos 14 ||| neg 32 ||| pos 36 ||| pos 38 ||| neg 43 ||| neg 48 ||| neg 65 ||| pos 68 ||| neg 76 ||| neg 90 ||| neg 96 ||| neg 103 ||| pos 107 ||| neg 113 ||| pos 116).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 27 ||| 2 ^ 28 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 76 ||| 2 ^ 87 ||| 2 ^ 97 ||| 2 ^ 131 ||| 2 ^ 136 ||| 2 ^ 153 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 214 ||| 2 ^ 227 ||| 2 ^ 232).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h27 : (2 ^ 27 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h28 : (2 ^ 28 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h227 : (2 ^ 227 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h232 : (2 ^ 232 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h27, h28, h65, h72, h76, h87, h97, h131, h136, h153, h181, h193, h207, h214, h227, h232]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 27/2=13 by decide, show 27%2=1 by decide] at ek; simp [b13] at ek
  · rw [show 28/2=14 by decide, show 28%2=0 by decide] at ek; simp [b14] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 227/2=113 by decide, show 227%2=1 by decide] at ek; simp [b113] at ek
  · rw [show 232/2=116 by decide, show 232%2=0 by decide] at ek; simp [b116] at ek

end Packed32Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L1Proof : Packed32Bank.R1.H2 := by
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
  have b13 : CertH5.Sinz.extAssign p w 13 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (13 : Nat) = CertH5.slot 12 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b14 : CertH5.Sinz.extAssign p w 14 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (14 : Nat) = CertH5.slot 13 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, true, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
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
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b113 : CertH5.Sinz.extAssign p w 113 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b116 : CertH5.Sinz.extAssign p w 116 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (116 : Nat) = CertH5.slot 51 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, false, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b13 b14 b32 b36 b38 b43 b48 b65 b68 b76 b90 b96 b103 b107 b113 b116


namespace Packed32Bank.L2Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed32Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xffe).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 113 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 113) := by
  have hr := Replay.Compact.run_sound f s0 2 code 0 1 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed32Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 113)) (b113 : f 113 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [226] := by
    by_contra hno
    have : (pos 113).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 226).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 226/2=113 by decide, show 226%2=0 by decide] at ek; simp [b113] at ek

end Packed32Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed32Bank.L2Proof : Packed32Bank.R0.H2 := by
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
  have result := Packed32Bank.L2Data.last (CertH5.Sinz.extAssign p w) (Packed32Bank.L2Data.link m sz extraU0 extraU1)
  have b113 : CertH5.Sinz.extAssign p w 113 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (113 : Nat) = CertH5.slot 48 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (48, false, false) (by decide)).mp ⟨i, (coord (q i) 48 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed32Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b113


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  (Packed32Bank.R0.main (Packed32Bank.R1.main Packed32Bank.L0Proof Packed32Bank.L1Proof) Packed32Bank.L2Proof)
