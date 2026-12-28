import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (∀ z ∈ ([(37,true,true),(59,false,true),(0,true,true),(15,true,false),(31,false,true),(44,true,false),(3,true,false),(31,true,true),(55,true,true),(11,true,true),(11,false,false),(41,false,true),(19,true,true),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(37,true,false),(59,false,true),(0,true,true),(15,true,false),(31,false,true),(44,true,false),(3,true,false),(31,true,true),(55,true,true),(11,true,true),(11,false,false),(41,false,true),(19,true,true),(42,true,true),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738238467)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763)))) (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 10939850883) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 1105927))) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109776551452418818180) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 25840603750407) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 1187857) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))))) (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 117108525670533) (leaf 1237015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))) (.fork (.fork (leaf 47832447000599) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 48929945346069) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378251) (.fork (leaf 2080595987) (leaf 2080595979)))))) (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550660251))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870927) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621)))))) (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 88255274414894044026257412))) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 1417261) (.fork (leaf 33538124898317) (leaf 59927477723179)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 1433647) (leaf 34637770743847))) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 61027123585039))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446953)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 33538661834773))))) (.fork (.fork (.fork (leaf 29140480991253) (leaf 33538661720085)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680279)))))) (.fork (.fork (.fork (.fork (leaf 30239992635415) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185))) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 136902151184567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (leaf 8657575997) (.fork (leaf 8657575993) (leaf 8657575985)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295)))) (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 127007486173319)))) (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608))))) (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595131529) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 44535388872717) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849485) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61029271330891)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 122609439695047) (leaf 131406606491851))) (.fork (leaf 122609439694991) (.fork (leaf 122609439662223) (leaf 139639713815582235803861190)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))))) (.fork (.fork (.fork (.fork (leaf 51133264076821) (leaf 64327135043605)) (.fork (leaf 134704738771093) (.fork (leaf 134705007206597) (leaf 121510330671253)))) (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 1761367) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 122609976533143))) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 1777753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 48934106505241) (.fork (leaf 123709622509781) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 136903762026697) (.fork (leaf 136904298930377) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 1810525)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664121374)) (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 140202833862863)))) (.fork (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 140202699514015))) (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 145080544100153216969933008))))) (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 6778806339) (leaf 6778806307))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 59930162520133))) (.fork (leaf 59930162520101) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 134705544192197) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 146893563953245979992965286) (leaf 1908841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 62129453998121)))) (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 139104127590605)) (.fork (leaf 139104127393965) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (.fork (leaf 62129856946257) (leaf 62129856913489))) (.fork (leaf 70926084186217) (.fork (leaf 70926084153425) (leaf 111225898279995991999184944)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 151729562420147570182111414) (leaf 2039929))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 136905641238713) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114816747)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))) (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 139105067245789) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))))) (.fork (.fork (.fork (leaf 4260113) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739)))))) (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4210975)))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))) (.fork (.fork (leaf 4260151) (leaf 4358455)) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4227397) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789)))))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4325715)) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4276567)))) (.fork (.fork (leaf 4342103) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4325753) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4292991) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4424077)))) (.fork (.fork (leaf 4489613) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4489631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4407723) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4555183) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4407743) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4407751) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4489677) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4538831) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4473319) (leaf 4407791)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))) (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))))) (.fork (.fork (.fork (.fork (leaf 1990795) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232))))) (.fork (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 286739) (leaf 1335315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))))) (.fork (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 1794083)))) (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 11543207980))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))))) (.fork (.fork (.fork (.fork (leaf 109962706092076) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 1794115) (leaf 1794243)))) (.fork (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97)))))) (.fork (.fork (.fork (.fork (leaf 469803011) (leaf 1275109379)) (.fork (leaf 2348851203) (.fork (leaf 2348867587) (leaf 4496580611)))) (.fork (.fork (leaf 9866109059) (leaf 10939949187)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 90718904295555) (leaf 90719172731011))))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 118482109776551452888604806) (.fork (leaf 118482109776551452888604804) (leaf 81000834017446539126980612))) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 95118293049477)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 43433863553039) (leaf 43433863667727)))) (.fork (.fork (leaf 79724190736521) (leaf 97316511015053)) (.fork (leaf 88520417976457) (.fork (leaf 97316510998665) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 99516339626117) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 10537361547) (leaf 12550643867))) (.fork (leaf 14698127515) (.fork (leaf 51129237069845) (leaf 88521223397525)))))) (.fork (.fork (.fork (.fork (leaf 103914386186381) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 88521357615255) (leaf 88521357615247)))) (.fork (.fork (leaf 122606352326811) (leaf 105014032031895)) (.fork (leaf 105014032031887) (.fork (leaf 125736550106432867944038544) (leaf 55528894275589))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 100617059360903) (leaf 1400875))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 33538124898341) (leaf 59926403964965))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59926403964941) (leaf 59927477723173)) (.fork (leaf 59926403915789) (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 130303739125925) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 61026049810447) (leaf 34637770711055))))) (.fork (.fork (.fork (leaf 61026049777679) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403519221927) (leaf 105015105904783)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 130572843752768134553338000) (leaf 131177380490088539141456018))) (.fork (leaf 64325524299797) (.fork (leaf 93091568025198314593222676) (leaf 134702322573477)))))) (.fork (.fork (.fork (.fork (leaf 134702322458773) (leaf 131781917195880447467733140)) (.fork (leaf 34638307680295) (.fork (leaf 65425170161687) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453901670706190794902) (.fork (leaf 35737953542169) (leaf 66524816023577))) (.fork (leaf 106115288719541) (.fork (leaf 68723839311901) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 134200063987519584241811612)) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559201)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 97926681115943859833552900) (leaf 117111747289221))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125907840311429) (leaf 48933703852103)) (.fork (leaf 48933703852101) (.fork (leaf 128106595147913) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 130305886871749) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 100948774286038799349235726) (leaf 131405532717199))))) (.fork (.fork (.fork (leaf 131406606491847) (leaf 131406606491791)) (.fork (leaf 62127843434513) (.fork (leaf 101553310987325458780586000) (leaf 114912858316945)))) (.fork (.fork (leaf 114912724066449) (.fork (leaf 64327403610133) (leaf 102762974726248130400518164))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 52232775721031)))))) (.fork (.fork (.fork (.fork (leaf 65426915254343) (leaf 65426780905495)) (.fork (leaf 135804653068499) (.fork (leaf 135804116164759) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426767385) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 105180088500219139439820828) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 139103053652125)) (.fork (leaf 140202833862871) (.fork (leaf 7718346851) (leaf 6644326435)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772442787) (leaf 15235309731)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (leaf 128108474425509)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 65427854876743) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 66528037642281)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845)))) (.fork (.fork (leaf 148707174052606756505026732) (.fork (leaf 70926084202605) (leaf 62129722695761))) (.fork (leaf 70926084186193) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 112434528969722038816768052) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 66528440279127))) (.fork (leaf 140204444672215) (.fork (leaf 136905775440087) (leaf 141303956300021))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 8389615731)) (.fork (leaf 8255266875) (.fork (leaf 16980599003) (leaf 17114816731)))) (.fork (.fork (leaf 17114816699) (.fork (leaf 68727732084829) (leaf 68727732019293))) (.fork (leaf 139105067245805) (.fork (leaf 139105067245757) (leaf 139105067180221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243532351)) (.fork (leaf 140204578824415) (.fork (leaf 4243717) (leaf 4210951)))) (.fork (.fork (leaf 4227341) (leaf 4243733)) (.fork (leaf 4342041) (.fork (leaf 4243741) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4227389) (leaf 4260161)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211019)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945))) (.fork (leaf 4211027) (.fork (leaf 4243797) (leaf 4260191)))))) (.fork (.fork (.fork (.fork (leaf 4211047) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4358521)) (.fork (leaf 4325755) (.fork (leaf 4473221) (leaf 4505989))))) (.fork (.fork (.fork (leaf 4505993) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4424093)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4538781) (leaf 4522399))) (.fork (leaf 4489633) (.fork (leaf 4440485) (leaf 4407719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506031)) (.fork (leaf 4506033) (.fork (leaf 4407731) (leaf 4440499)))) (.fork (.fork (leaf 4522419) (leaf 4522421)) (.fork (leaf 4489661) (.fork (leaf 4424165) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4456951)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4555261) (leaf 4489727))) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 112159850332176)))))) (.fork (.fork (.fork (.fork (leaf 11677319187) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 112161729380396) (leaf 100067235512366))) (.fork (leaf 112161863598126) (.fork (leaf 112162266251316) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 112163608428616)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.sepC 20 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7d303d340e9a1b4c0b4d80d3075341a980a9b8253005343c981c9b03260526809307137831301134109a004c1f8d83e301e343718171b80e3076341b180b1b04c600c687a303a37c0d18151a028d0e460646c0918111a008c1f0dc1e180e1a1b0c0b0d80c3074341a180a1bc1218021a1e0d07060306c1418041a1c0c0c0dc0818101a000c1ff583fd01fd437e817ebf01fa0efa837d40be813eb00fa0f7a83bd01bd70d7a057a80bd073d60cf404f5047a007af0fba07ba81dd436e816eb01ba0eba835d015d704ba00ba879d039d606740a75013a0e3af831d011d410ea00741fb583ed01ed43768176b80ed076d41b680b6b04da00da87ad03ad781ad02ad40568396b065a025a822d002d70f9a079a81cd06cd60b3403350e9a069afe05340935009a878d038d606340a35011a0e1ae0c340435041a001ac3fa81faa07d41bd5e0bd403d50eea83750175609d401d50f6a076ae06d41ad5056a016ac39a819aa04d408d5f006a0faa83d540ea836ab05aa01aa87550355702aa04aa8055079560e540655052a012af0e2a062a8115410a800ab0fca07ca81e506e5705ca01ca8765036560594099500ca0f4afc1d280d2a0a95014a0e4ac1928092a08940095c3e281e2a07141b1582c500c543a281a2bc0a28122a01150f0a070ac0c28142a02141c15c1828082a0814001587f903f940fc837cbe0be403e50ef283790179609e401e50f720772e06e41ae505720172c39c819ca04e408e5e00e41f6507b203b2c36c816ca03641d65c1ac80aca096401658799039940cc814cbfc04c838ca0c6502320432c00c83f4a0fa407a5c3748174a03a41da58369016941348034bc3d481d4a06a505520152c3948194a04a408a5c01483e4a0f24072586c902c9406483a4be0d24052504928049078960e24062505120112e1c240c2502120412c00483f8a0fc407c5e1bc40bc501e287710371605c409c500e20f62e0ec406c505620162c3988198a04c408c5f803107d141e8a07441b4582d100d143a881a8b81510251402883c8b07220322829100917871103114088a0844004587e103e140f08370b82e100e143b081b0b02c204c2806107a17c1d080d0a0a8501420e42c1908090a08840085c3e081e0a07041b0582c100c143a081a0bc0a08120a01041e058381018141408040b8701030140808100b00020ffc83fe01fe7f0dfc05fc80fe43bf01bf302fc04fc807e07be7077c037c86be02be602f81cf9067c027cf047c007c87de41ef00ef30dbc05bc80de075e706bc02bc825e005e61e780e79033c053cf809e071e418f204780879801e07ee41f700f7386ee02ee407703b7306dc02dc826e006e787ae03ae40d720ab802b9872e032e409701173802e07ce41e700e730d9c059c80ce074e7e0d380539049c804e078e60e380639051c011ce1c380c39021c041cc00703fb20fd807d9e1bd80bd901ec87760376605d809d900ec0f6ce0ed806d90d6c056cc05b039b20cd804d9f046c006c87d641eb00eb30dac05ac80d60756706ac02ac8256005661e580e59032c052cf012c0e2c831601166085800590fcc07cce07981b9905cc01ccc3b301b3205980999ff00cc0f4c83a640d301533014c0e4c832601267044c004c87c603c6607181b19058c018cf0e8c068c81464123002330f0c070c818602867010c0e0c830601066081800190ff407f4f81fa06fa417d203e81de9837a017a413d003d387ba03ba40dd035d305740174873a033a7813a023a401d21f680f6981da06da416d006d3875a035a40ad012d300b40f34839a019a7e0a6802690e34831a011a6086800690fd407d4e07a81ba905d401d4c3b501b5205a809a9e01a81ea9075481aa02aa602a81ca906540254e08a800a90f940794c0e5036520b280329f0e940694814a4125002530f140714818a028a701140e14830a010a6082800290fe407e4f03e40de482f200f261dc80dc902e404e4e01c81ec907640364c159005921cc80cc9fc0990119200c90fa407a4c0e9036920b480349c3a901a92054809498052079241c900c93c149004921c4906240224c109000921f880f89c0f1037120b8803898762036240b101313e01881e89074481a202a2602881c8906440244e088800890f840784c0e1036120b080309e1d080d0902848242004261e080e0903040504e02081c0906040204c101000121ff00ff1f81fc06fc417e203f01df1837c017c413e003e387bc03bc40de035e305780178873c033c7813c023c401e21f700f7181dc06dc416e006e3875c035c40ae012e300b80f38839c019c7c14e004e21c7106380238c10e000e21fb00fb1c0f6037620bb003b1876c036c40b601363c03603d620eb006b182ac00ac439601963812c022c401603e630798039886cc02cc7f80cc074c41a6205300931804c078c41c600c63828c008c43860186302180418800c07f4783f401f4437a20bd003d18774037440ba013a3807407b441da00da30d68056880b407347c19a009a208d100680fa8c1ea00ea21b500b51c06a03aa20d5005518254005443ca01ca3c0ca014a202510e280628c08a010a200501f91c1f200f221b900b9180e4076441b200b23f04c800c887a441d200d230548014887240324702480448802407c460f1007110d880588f01880e88834440a20122300880f08838401847050801088704030460410081100080ff0f83f801f8437c20be003e18778037840bc013c3807807b841dc00dc30d70057080b80738783380138411c001c30fb007b081d806d8705b001b08758035860560096100b00f30fe0e60066105308098071860c60046104300030e1fa00fa103d00dd0c174007421da00da1e05a009a100d087a803a8606a00aa101500e50e0ca004a104500050c3e401e4207201b21f05900190874841a400a4304900090878803887031005108088070860c20042104100010f0fe007e081f043780178301e00ee083700170704e000e087b003b0606c00ac101600e60fc1980098208c100600fa0c1e800e821b400b41c06803a820d4005418250005043c801c83c0c80148202410e200620c0880108200401f81c1f000f021b800b8180e0076041b000b03e098001810f4083a001a060a8002810e400640e0480088100400f80c1e000e021b000b01e03001d0106800280c120002021e000e01c0c00140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8a92c4c2e4410913989855b838441861318984c58212c1816088b066d8256c72113a89860582d2a55130bcd049f4ca261c160caa9144c35643fa6331104154d22617ba0cd304c98364c61130d330fde8359c5e130d3b07534dc26190e340905c983e1256130a7b074382e141f0a0b930bf84d4261b060abc9284cb74412193909940482d8a52130cd31b50827741a7609271550830ec1c260e6706994c8261ace0d3305938acc25813099306994d02610f60c871c04c5fc4170928098469833cc59812009866d83b6c18160d0b04158ff8410320b5899f8c2c2c1a9523f186058d4427be30c1d1af84b7c61522088c9af8cdc0411ea39f1869d8351a53e30d8704238311c18760b3b045d839ec3f7608a711804cbc62f860b629178c83841db93cf18be18296c16c534f1866983d4c16a609b31878c25cc1a6520f186058342c19b60a5b0fe982f0c16c52b71845d8369a66e308010784820ec1cf63571866082c44159139718784835ec15f62b6105644f9c61eca0d329738c334c16520add06d28c58254e3099d06994c9c67a620ddc9138c3c241076093b061d834ec1b763a009438c377411a60aab044d82af46982094316c8832e257630ddd04698290c1c860a6296d8c3cb413a935b193c883a024b630f09049d8df441a760a5d06bd8da84193a0ac89358cdd8416c53ab18bf6820d411e932b184008288479630cc1041d830ec19760d609c58c2cec1e4d28b1874e8d38261630f1d1898482c619420b2117004bcc613ba3a21069949cc61dba085d05644acc618ba0edc9998c30ec1ccd233185e187f4a7a632351055e8298c4aa2089a9c98c2c841d01293186e187f4a626317ed06ea8e7427c63285106844b8c61a1634309b18c2c1c1e0e0c3b071d839ec1cce0b871ec08b24268630a2b05ac490c610920c65050a4a0c61b860eb29818cf24414292031858582daa7fa3342107404bf46179a0e3e9be8c20ec12760c3b069d8249c1ace21809ee8c3d645c012dd1861885fac1c160d8a9ce8cdb447b0236a1069d85f1c144e3cd09b68c39ec1af60c3b069d8209c2f8e3cd18496836b259a3201104ad4d3463ffe1fcd0be6821fa51a31fff072b828b41ead3f5186058ce425ea30ccd076189d461aea3b5193b082d8a56a30e0b0bf54cd4650a20e0891a8c234c164634c11b1087f4a4aa30c0b042d4e5462f820dc1068489b8418613e5184008da841a76093b06608224416620dbb0fdd830ec16760e6707938ea8250a30d4b0585838ac16b13f9187a8833025f23093b06604de461816082a93c8c246416b13b9185ec83b041a113391841582d62472308a1075083ce25b230f21045c4d64612720a1492c8c30ec1b753991846982f2c15b61fd3045282c941a31369186e4821224d230cf104244ea4619820d7b1948c34ec12752291944883c2279230d3906ac4b246580217949a48c27ac1116092b05ac4a2461cf60cfb05648297419a208689b88c22a41ca1271186058202a76230e8104788212266230c0b066d48c461d020af10438821226a230a4b0484494463fa6088b04ed4a44615220ac89888c27641eb12111879987f4a7c230b230fe94b8461a160a9a9b08c2f7464420ca317704a84617ba0afd1e08488466dc20a5a9e08c3bf417652c11840083a8c1a9a0f73063083db42f69201184458212a7fc3090b05158df8673820e8093f0c2e6418893be1844d82af257c331411fa08a3047bc3098b04258302c1116089b066d8256c5b8121e1855e8fb861816089a9770c2c0c1ee536e186858252a4dc32ae104a54eb8616160e2a9570c342c171532e1860587eaa45c3082305d94f3861a162ce185158356269c31fbb183082cec153a30e187938277241c309dd054e8c5825ec309a106984dd8612ea2761852d8342c15d52b61852e821a266c30abd11b0c3b0c16c53d6185ac82d8c6ac30a2b06858296a72c309271c4082b2262c30c5d0699485861e120cd306bd83e1c164e0d671b5082b241dba1fa9072e85e5448c30db306994e1861a760f870bca4c1861e120cd306dd87eec18760b3b073d8399c1e4e0ac90699839741db935a184ba896861ab209eb0445824aa63430ce506994868618420cc09f50c34ec164d2ea1872e834ca6d430b2706b38ea86580209dc9550c2f741d4e0c670fde8b2861aa60a0307a9492861d7217fb1450c30ec180d30a1866a8303241431fff057682c7414193721858483d8411c217d09590c234c45022cc105b14f48619b60c0b0415825624a430b09046987f4c13b6088b05658b886142208489b10c2a6c1a160eda9d10c399c54430c3b04934c88618ba0ca306a64f08618162c2184158356268430ddd04698202c6f823f409810c377411a60b4b18a08df0618160a4307218c40257830bdd05be833f41ea53dc18532822e25b83228118e04d70668020b0892e0c38ec3ff539c1844c835625383083b06604c7061bba08d31d608390c69822a810fe94eb061bba08d307318358c14862cc1857987f4a69830ddd04698390c608128c192a083a042f2208309fa0c377411a6080b048583c2c18160d0b04458216c1db6099b1620495061612318114c08212262830ddd046982d2c11960acb06058342c1116085b054d8276c588322810fe982bcc55020d631820c248c15792041858487ffc15be08489bc0c29741591278186188270416b12b818fce83b7267030a5d074e82b227b030f090534825a41591258185848ba0411a529818428820c2630317e106184860658020edc9f40c244c3f792e818be9821226d030b09046982e243fa52a81857982b0c16c52281867982c8c1ac52c81878e8373413b9248187ac822e271030c3b073d4a206157a0e8104cd8222c1e152f01876187fd26e030d6716008ec062f760d7b059388c0616620d31078483b7413ba17a9049482b226203085b073148406164a0e45050a4b8063f720f389b00c2f0c114a1fd89d00c35ec1a623201866882b2244030ac906a8833025803300106694d0061d02084904858342c1195300186f985fcc1a65) (ReplayFast.packedGroup 6 0xddd04698348c1c461fd3154082af258cb0e99055e4d19618c20e4c9232c2f7460ca0cd29432c28441861306584f18378c1aa53fa5866983a4c1ce60c5905dc4ee965d4a1fd295d2c5e4c1aa533a592c888a42474b0c9d04ee4f69613ea0a4c96d2c34ec18cd35a585da82a8c1c9939a58784830a45e8931a58400834c45e723f909752c370c16c536a5866987eec60c20b3b06d98c382454b083b073d88802594b23f90bca8a324108e0b51059d8cb12414b0e6707b3830ec11760dbb049383dec460133258669833941ce60973075c83b74724b2a2106034a49618160d0b044d8296c16c60d6307618b962744b17ed071f4a8961cce0d6707b3830ec1a7608bb06dd824ec1ef634789812c249c1e4e0c3b059d839ec3f7634789de2c249c13b92bc5862e83a8c129923c586958f7161eb2280496e2c234c15560cdb0fe982c8c14ca0cb890e2c27741dba2ec5844e8c5826d8b0f27166282cec1ea232c58fdd834c2458b1f9d06f683b72598b09270793830ec16761fbb069882cc419a2337097a2c38a46b720b3093a2ce32414c53b4587848334c1a660f65062e83dcc730a09e7061d838ec1b760a3b04bd8e6e41591364587848399c1ace0f67061d834ec11760dbb049d83dec1a6239b919004c116161208d305e282de25f0b0b090fff85e741d520a1495c2c302c14960e0891c2c2c2411620cb105044d6161be20c8492c2c37c41d09398586698399c1dce25f890c2cec04652227f89742c7eec60c20b3b044e8c382550b0c3b11484ca1618160e0b144285eac1a4a0c7106fc4e2161a762b049442c2c2416961fab15ac821225e0b0cd307c38359c7ef217949582c341c1d0e0f7907c24f41619a60d870623830ec11760e670453884161a66089d04ee4b8163f660d629b02c2c2411a6098b04b58216c10620c31050a8358c19520c7312904a01611a60aab066d8f6e27ff30cdb12a88358a6ff30965050a49fe610020d31179c82d44198123f98472823442f2a24b90698497e61ee60d329cfcc39ec1ef60c3b045d8249c1ece36f991788334a4df308d31b1c8396410560c2b06058382c15560cdb06558b6e43fa608a510ac4fde6134a0d3297bcc216c16c5377986b38a9c46d413b79869485e5256f308d30415828ac1c560c0b068582c2c19b60a5b046d8358c16c60c53042987ecc42213a79869d835ea54f30aa50bca4c9e61c1617aa913cc200410c217a105dc4d1e610020f09069882cc416a208d11ab84fee61c420cc097dcc234c1e960acb07058222c1d5609db1edcc7f4c5b730b231ee04d6e63f7638b104ee4e6e610021fcd069882cc41ea20b1106604dae63fa63621055e4eae61e420830955cc25d411420830915ccbce41e220bbb12e0830e249730847059d87eea51730ba9076e4c2e617ba08f5070182bd25e730f1105984dce61e12083b049d830ec1a760dbb06bd82cc419220ac8929cc2c241e720a151058829446d220808971ccd30414c53639851b825e4189d3a3986f3825e4122d3239869582aac7ba13c399dd483c12587329c912e44d0e61612080b05a58a0e64b120e80981cc262c17160c0b06858202c14562ca89decc38442f8617d899ecc7f4447b3098b05c58212c18160d0b04458226c19b60a2b04ad8a0246db30ddd12e482d6463120d63116cc35641cfa2cd98bfe82af269b30e4706a382d1c18760d3b059d8329c1cce0b2705338cca276b32e2106184ad6619e21fa5078248d6617060a749eacc2d2c11960c0b0685820ac153625c905ac4856617860dd89f2ccf08410152e59871182af26cb30ec104044996610020f09041d839ec19820ac905608e5a268b308011f4c82f7270b331a90605820ac1ab21fa312e48326c15360e0b068583aac165624809eccc3b6c50112d9984c583e2c18160b0b066d82dac43332809050a4fa661dd20be904a78293c14f22a999b188ca6616260c04914cc37741016090b07858302c1a16088b04158216c1db6099b05ac8a02476330abd073e82d8a6633089b04cd8302c1116098b0785830c410220e80988cc202c12160f0b06058342c1116085b076d8266c501233609e0cc3dbc2f5e0e3f053c85e5450330d8707c38311c18760d3b045d8329c1cce0c6704538cca247d30ddd04c58c62418160ec31df04e7a61bba08d3079e8290c1c860e63042d8296c12b60c0b06858222c10160a2b0425893a64f020e809c74c390c1cc528e985ee83cec64d208bb042183e0c1b4e1fbc9db4c2c241ab239a90415833c4181631689ab4c24e44ad30c1906ec4e5a61d9235c094b4cc1a46cd1316985a58212242d30f191dd4837c41e09366986ee8234c19c60ee304424c9a61076093b1be8830ec1a76086706b38d3c46d4130699e1087eaa40d337a9049b829e41a6d37a9873c825e4135d3ba98fd5821ac18160e0b04158326c4b920d5892d4c8fc4101539a986ac8de44435131a986f8886a613561fab06bc83c126d531ff1064249aa610ee0e7905f74aaa62f6e0e7904f748aa6156e0e7907b74b2a61d020a9906ac492a614963ee110144a2a655c20a2a9854c3a841d0120a986848fca667e20e2a9794c364c4fc1372986ee83da419d2338906274cca617ba0c1d04ee83b7469e2252987c18210c3f792929868987ef26253080105ee8334c1dd209e905f4830141f0a0e131604488a61016287107404b0a6169608cb06058342c1056090b15e4480a614960d4b060582c2c10160e2b15e4c356467930ddd064c8e7045b9335b1055e4d7261b261fbc92e4c37741d06350894e4c222c133531c984698226c15360c0b06858216c1db6228111988ac824593081907404f3261bba08d305218390c12c538c9873e82af25193179506c38211c18760b3b19b887eec16613b4985848377410aa0c55072a87e5c3fee0e5f071f831d411d60aeb06058342c16960c1b05c58212410620af10554831b2589308b507404d12614963ee113c44e12614fa0bfd055e4c126170630211a108398c59a228c093c4c377413060a83055e4ce262f860e11061882f646512)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2bdd84e1830647ac123dd844d8266c1816088b0415823ac1e160d5910eec25d45f2a30a8976ec377469820abd06b183264786932dd878487f3479bb0edd062e8297449bb23ad05644e376590226f50493834ec18760c67073389d7616a63b5d99ae83d4a56bb17c30ffa4cd7617ba0cd304898284c6abb1fbd0749834ca72bb09f1191a4a5761612088107b08338419ae0dd7048b85f0c2fb208ab06558302c1c16089b062d89e2416c5285d85848226c15360c0b0685825ac119624309dcec3adc145a093e99cecb8444b91239d91d6834ec12760d0707438351c1d4e0c671b4e8e47466ea09b69b4ec200417ba095506aa83adc7be2093e9e4ec2c24169609cb0424833c41351289d938e85e541e120cd306d2834a45e61271d86698361c188e0c3b045d8399c114e0d3304ce82772723b080105ee8334c734a20a51236834cc133a0da504ee8249c1a4e0f27061d838ec167608fb067387eec16523ed506988cdc452121fbd0bd087e641ef20d9304224b7b663da087907a78e8b41aca0e4e98f6c37741ed208e90574821e46c5926ed853883a0275db0b090469829d411d60ceb0575827ac41ca0c0b07058342c11161fb305a587eac14d60b8b06b5824ac10920831050a82d6411520ca5067c8e53262db0cd3064e82774124e0d27061d838ec1cce0ce706998369414263ed51550491b619a629f11052834cc133a0da504ee85e54124e3025061d8261c1dc923ad9bbc8334a7b5b08931ca64b6b610560a2b07158302c1a160b0b04d587eac1ad60d4b1ca68285410120af906bc48ab6169608cb1656c302c1a16082b04858a2b61536252c9856c34cc415b0a131f96c227413592f2d8784835ec1c0e0ac90472823441b71232d879d8adc43f792d2d94a6823945e09252d94da83772725b0d5913c88c1d2625b0b4b1ba68302c1d862f789b16c2514645a0e589d16c8a044aa22ccc9916c234c10560a2b06058342c3f560a5b170282212605b0e110be18f5527f9b0b09050a825ac16d60c0b058582d2c1f163b589ee6c5e8468c92dcd8fdd828c26b9b1fcd1b2249736109623e904458288c12b60d629f66c28dc1cf20e4e9b66c234c3f66087306b64ab361ab23ab906cc48b361ed208e9072c4b3361bba08e906748a012719b0cd30fe68db146c8a2ca51230827726e9b0ddd05a58232c18160d0b042d82a6c5cc92d4d86b285e526a9b26f51a6c8add2729b086506424a5361e120cd306bd82c9c1ace0ac9153883372749b0c3b04334a936179a0e0f1126c3024471a0a4b04a58352c18160d0b05858226c14b60eeb11aa4de361e12267506694ee361e8a0e09110888d82471b08151e3a4f636541a330d137a834ec1bba388d13468bc52431b0bdd171a8ca344baa0af49346c2b1411ee0e1919a84ca36100230b9171a820d419ea248d86da83302711b0ddd07048292c1a960c0b05858226c1c560abd170682d62661b0ddd054a8f604470a0d7b0525834ec18163e31044d82af45c1b087d070c823dc741b0b1315504a8361bba09fd19fa82a547b02238506bd8292c1a960d3b060582c2c682a0c1b071583c4c76ea0d5899fac2f744dea0d3b07538319c3f7a37e51f7a8382451ea0a4a9f7ac383c122636f5971a83d4a4deb0f090669835ec164e0d671b5083b74113a0c9d153a4e3d61cba0ac8947ac302c18360f351a3a839b25eeb0ba905644ddd63f7a0c3506604edd610060e6c95bac34ec66eb0ea706338b4d27aeb0f0906698329c1d4e0c3b069d8249c1af60d671b5083b744ceb0e9d054e8a9d65d420ac8993ac306413860d7c9e3aca0246c2a0cda9a3ac3c4c64292475971a833d270eb1fbd061a8ff9260eb0a990740481d6100228e917dac29841cc20cc093dac37741be2090905258352c18160b0b04058226c1c5629b586ac82a641d322dc89f5ac2c241bba08d306e282f14132e0a9f06f88242414960d4b060582c2c10161fab044d838ac190a2de5064982a645b912b35850c83864466b0e811e9ac266415792d3585ee8b8d4732a393587a9833d415ea0b03077e87ef25c6b252905ee4d8d616120f5f07078395c10913235873883a02446b1f9104184f0d679c20a5a961ac3564153224e8921acc9e41855383586ee8c754606b0d5904cc82d641c320abc9beac23f41ea527d5873382f3418763bc499eac2ad411d923d5846987f4c46a23ff89aeac3364137125d58fea87ef273ab17cd05db4a75662320ddc98eac3a0414320b589f6ac304c57820bb29b6ac2f741b260b5304818211265ab0e6d060d8302c11d609749a6acb154153239e89c6acb28417b928d58fe6826da61ab0ddd070c8286451012f55853382bd416760b469daac5f0c16c63555050648d567dca0b629eaac2d8c181a355595a88316a4aab0cd3073d83dec187608bb049383d9c1dba09dd062e8918254ab09b306a94c95614260d32912ac2674179a36a0962ac3564168a0c3104ac820c4138234390608834625f2b0d750fe082d624f2b0bdd041d83cec187608bb04338369c4a520b5292cac28b46e01399586338d0541f060b5290cac7e442f2208a2974ac37744e2a3f1506fe87ff41ac6085b052d8302c1a161fab04a58d7941e0a0cc5057b4fc561bba2f15855e8ae141135271586ee8331415ee2115055e8226c19360c0b07058292c10d635e50642484561d320a850fd58d85618160a4b11c24e856145a0d3b1d804c85618da0d9d1a0a8fa841db9341585ee83a9c18ce1fbd05a983df41aa53fe584da833025fcb0d2314984df96198a0af7074c835647e520e0891f2c26141bca0a8496f2c35141e0935e586f288e124bcb0e0b0bf58303253cb0edb0fe94c7963f4a084890f2cdb1413b93ee599b28358a5dcb080b048589b9618160d0b042d8f66416c522e58fe68db141db92ce584058242c18160d0b042d83b6c56c920e5847582bac18160d0b066d8296c56cb280906b14cd961bba0d751c24825d25acb0abd051187f4a4acb17f506ba4e59613a20ab894b2c2f7419a609e305f182eb25ccb0abd05118358a4ccb) (ReplayFast.packedGroup 6 0x98b04758216c2f360acb0618820c41aea0a110bfa821241cc60c5114c08228a6d5732e1052549aae1ad230ab05228caae158a0cc506a783d3c10f209591c55c20ac650a0c2a9855cbcac182a3d2114044bcae11a6087904ac820ac18560a2b04958302c1c160d0b04458336c2f560b5b052d827ac16c60d6306ba85f0c1b8608d5062787f4c2f660c7316f687f34479608130ff987fb47a0a1795071282a941e8a0bf906a748f2e118a2b789ee5c20ec12760c3b069d8249c1af632dc98e5c346412b121cb843c8bb2a7d97387306844bb2e161232cb0458832c41712224c9965cd62c49e638f310658d2cc56660d7504ba82b54589120cb85848377411a60dc50be28374c70960d7504ba82b5458960c0b042d82d8c1ac6336505fe8326c13360e0b044583aac2f360f0b045188e441d012c4b86ee8202c113630729c25c377411d60aeb04f58302c1a16088b044d8296c12560abd06b185ff41e8a0d589ac5c377419e60ef3040a88c2c47ba0abd1f85823ac1dd609eb060582c2c1116080b06a5824ac1ab20b5904cc83a0417820d089f85c37741aea0975056a832d410063e59074048c2e1bba17dd07618335453e60d750475833ac15d609eb06058382c1a16088b040585f2c1836089b05cd83d6c191617eb052d824ac1cc60d591c9682d644f2233c9054983664183231b30451832841d420e8d04b64a7ce1aea08eb05758302c1a16080b05cd82e2c14b60c3104188398c102221950740493ce19aa2f509c79c3774556608eb149282baa7ee70c7911264bdce3f9a36c504ee88614193a2e8499b9c334c3f9a39729eb9cc1141bf12d7384338354a6ae71fcd1652495ce66620dba9cb9caf144209297385938cb7262e726730737485ce1e120cd30fe2820942f29267384038bcb41d4a0c91061c489ce12120d091639c2c2418e20a711d884e1ce161209f111884c1ce157a0cb507404fece189a2a2107634dece11a60cd306618370c3fa617b317828b4b41a660e1505ae8284c176531b3858483b0c5e0230a10be4834424d673a4d06434eace7ec638b29559c37741aea0975066a82b546c6534b397728370c416538b386ee8a58c47ba0abc9059c234c121629d516728342c144629e49599c377411a608eb05758839418160d0b044d8336c14b60b6307618370c5ac93633859a834d451013a33858487ffc16020f01044082d841ec208e1057083e242fce0c1706cb8215c1aae0f57056b82f5c18020e01064483a2410f221d292e9c370c4b9a1fd294e9c302c19b6280890e9c3d141bba279304798a02419b60edb06058342c13160dcb0415823ac17d6085b054d8dc841ab20b5906f382c641ad23f93055e832642ffa0803074c82c5c1cc60a97073c83594198a1fcd05688814c1cae097506768b14c2f8609169629c2b641a3208f91f918264c710a26f49029c30747bc53f9386ee839f412fa0c0c93c9cc38c1cae25e31b908379c1ad228d11e498af74747217ed0ff983b0c16c60a5b0685828ac16b20e19044b82b147bc53c9386ee8234c75c61ff31e89820ac14560c0b06858226c19b60a5b055e82d8c1ac60a2314984f44e10020ddd06ac82d6416320c1d1ef182454158a0cc5044b82a5c3fd20f19074c8245c162e0abd044d8302c10b60d63061182b4417720c070503830ec1c760dbb051d8bed443093de3903a8d36456ea3b0092f1c262c1716084b06058342c1116089b05158256c6db13ae39d1c839e4162e31c9176e4f38e10020d671512834ec1cc20a6117c84c38e6ac609ed1fb1c377466c60b6313a88296c12fa2e3099b1c377414fa0e7d1a48835d26ac720c3048b87fb478c5296386ee8b98c17fa17fd1ad04b98e1bba0d6310728296c12ea0d0b04018b38278c71ff316118c48c1ac6085b062d8296c1cb6095b06058382c1a160b0b0445839ac11360bcb051582dac10962edd06ac82d646e420b17058c83a641a320de71d1c82a5c11f20d6906b287f3415a20cc51f9185ecc732237f89f91cbc141a7625b1068383a1c1ef20801144e8e334170a2e8504d0824c41e220cc09891c377411a617fd05118356410560a2b06058342c19b60a5b1dd24b08e1bba0abd044d8326c15360e9b06058382c1a160b0b0415823ac10b61fcb050d83b6c10360d5905b18358c43862ec298e1cde341db921c38469821cc52612ec38469827b41aea0dc30fe988d443f6608d506cc838b41be20a6c9c61c3d1c1d8e09f504a64830e15b22f429fa1c2b4415712f4386ee8234c4f06354305b18358c517a0bc304398dae26a870ddd046987ffc10b60c5b052d8302c1c160d0b0ff583c6c113617eb058d828ac15d60abd06ac8200c2ffa097504c685e7415a617c3105049e0e16120ddd04698c00c16020f61057083e241bae0e0106448d40c16c60d63145e82f0c46a20abd044d8326c15360e9b06058382c1a160b0b041587f2c10d60edb06d58356416b21fd306cc87fa43f660c7306bc8d6126a070ddd0fff8216c18b60a5b06058382c1a16089b058d828ac15d60abd06ac8200c14ea3b55046a8a574114a0b1c9801c377411a63a7d15be8338c15c62efd06ac82d64103217c305b18216c1816080b060d83a0419420ea106b64bbf610560e2b04958302c1616088b04058352c13d609ed127ec25d41aea0d09048485f0415420e8097bec7fa4124a0b59121a82fe256fb0ddd18be82d8c1ac609ed11ee82af466ca17fd12d04c5f61bba085b1a1e887825cfb0d3b137a4d9f6198a0ac50ff74e9f6161208d3065882ac41d620b8906c7824045d7a089b064d82a6c63920c0b07058342c1056085b0fe5821ac1db60d5905b18358c517a0bc306cc8da043f66394c975ec3774157a28bd042d8296c18160d0b060d828ac1ab21ffd0401835b2517b0ddd046982d8c1ac60bc30bfe8288c45113b3d86ee82af4687a0b6306b182f0c6a7b0b0906ee8234c157a0a230bfe8356410560a2b06058342c19b60d6b0fe9827141b8a0a149a1ec216c14b60c0b06858202c14560d5905ac82664459127dd851589e447fc1))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1318444fbde1a8e3374977bc3c741baa09dd057a8e7c4164d32f784168f5d453ce3377069d8351c40ed38f795bb8342251ef0cd307a982d4c142630f097bbc29c410113777866982fcc13e60d3295bbcc9e41c953377849d8df441a760d7b06b38de346d4139778400837541eea0ab504da886846161367786b18302c173608a2953bc2f741e3a0dd5047a8c2e4156a1fbd049683df4135930778ff48376240ef080105ee82bd419ea0bd50bea892343f7933b79b7382914151a2a97064182c2411a60ac506628287c133e21d7060582a2c16961fab060d82e6c19b633370fe98cf5c1cb6095b05858222c16d6084b1080820c443360ca904a84ccde161208d305698219443763037171b820c412a20aa904548fe5a5c6f0b0905c583e2c1a160b0b04a582dac142a0d250424833c410120af91ed64c0de11a60ba3130b821cc10623c9d06c5828444bc933d7846987f4c1b86096304518866c2f4a0f8b10188840243af0b0905ee8234c3ffe098b0525820ac12d60beb068d8216c186208310508837c410120971137a834ec1d4e0ba706338ae5c4336084907b782aa419522101050a82c7415f209f90ffa8296417460b191fcb87f4c15b60e0b0435832141e260953048987ef41d6a0aa304414fe5e11260d6d05398386c1a161fda95cbc3d2c604e0e0b04328224c10d60a15057c83212532f0f09049d8df441a760a5d06bd8d41c44aa0ac8954bc2a34158a0cc5050f8267c642e0b6306b18370c662e0c0b0525820ac6c0a0b5904fc8ac5e1be20808998bc2c2411a60a8b05a58306c5b8e21bb0439821944c2e3c9d0444834947f992617858482544115236cc990bc2c2410b60a5b072d8256c18160d0b05858222c15160b4b04a5828ac16d6084b05ac820c4433609510454832a4101209f9050a4a79e1af60b2706b38c70c6d412ee78fe6887926dcf0b090fff8d29c794e2b6705798a02419b60c0b05f58346c454e09790bd785f0c56ba0c0d0be4834b416392b67858488a9c1ba20979115485ebc2f8626a705b18f55410b60c5b052d8396c17c2091106058382c1a160b0b05a585fac15d60b6b04248ad7418ca091d0fe68da841a76093b1ed38ec9c14ea0e3e9ed3c3d147e4e0a1517e8822941db209dd16e283c9c1b220b3b16e649a9e17060e3f05168ba6a654f34d9134d48a9e678e0ab69e53c33b4414e3a249a53c849c156e3727071f827b4414f0b831e0d4fc9e17063b5111ac4dc9e3f6a0a2d15934ec9e5f6a08009593c334c6a4e35cd1b628e8944389352784008398414c20cc11d128a16a424f0dd119e3833b4444e1fb51d124e89e1ac62fe505b14c89e1a3a0eb29113c38fc18ea0aeb068582e2c50ca3b489413c34ec6a0d3027846983d2c15960e0b044585e6c13b638db0fe94cf1e1e8a34c71c23838fa5b8f08d30fe9886ec19b60adb06058382c10b6179b04518358a4d8f0ab50fce83b74124e0c3b07a383b1c7b4934c7858482e0c46b208eb067582bac13d620e506058382c1a16088b054582d2c2f960b9b066d82f2c2fd60b8b06b58296c125628090418830c47312219b05468e36c142209511a23c228c195239ea9c23c2c2411a61fb51a9d82a34179a250714048dfec15a60b3306e18d41c1a7631870424828441a3a250898c3c234c15e2208704188262c1b160f8b06058382c16160c1b078d85fac16d63ffb0ffa82acc5f092087858482aa47ff60c1b070d8302c1a16096b05f58216c3f3638da9a83cc82419a5250785848336c15b60c0b07058262c1d160a1b04188e62443360951045482aa42f5e0f6f053c8ffec500f0d3b1803c2c9c56622f9a9ffdce6541e260d6c9bfdc2c2411a621bb07b788bec3fa60cdb056d8302c1c16098b07458286c10620951045482aa44dea0d6d069d83c4c732922fb8bd98fdec19062e35181683a9c2f5e0d3b053c8be6a7ef70b0907848c1ec10920f2907328b5ec1a760d7b126e4b5ee732a0f13057882e741ada0c1b048d8302c11160c4b0525825ac18d609090404828541dda225b06b882be4190a099e983dc2c2414220c3106c583e2c1c160b0b0bf582dac101a091d0fe48da84142a0d3b04328896c133d21bb85848234c4336098b06c583e2c10960c0b070582c2c11160d2b066d85fac16d6095b0fe982c8c14ca0963050a8c4445b8a08510424828443f92080c9a9dc3c2411a60b4b07a58332c15960c0b070582c2c1116098b04b582fac10b60e8b050d85e6c1e5609db04188e62450120d9107ac82a34179a38db0fe985ecc79b60d15078a8f06445020c831d6d834ec1af60b2711d683b745eea39709d6dc3a9c18ce3995132d83d4a79b72f9b069d83a9c5c6a3b5a9c6dc234c15a60dc30ffa8258c156608a3059c8285276b70b09046987f4c2f662f9b069d83a9c18ce399507a983c4c4cb60951045482aa41ad9265b85ee8bee41e32385b04cf4896e17ba0ea706338e6541ea6385b86c98fa0250b7093b1be8834ec18ba2f9b91d6885826f370b09056283314143e099f06848242418e226909acdc2c2410620c310408828445071219b85848a60476b12e9b9a6c881d44d3733751d4dc34ec55370d7b14b94ca6e16b22e1b19e48cc6c40d1349b998d82d6249370cc5129683a5a51370cc5129683a7a41370d59148d82d625e372465063b8e85418cd3b1b850c8c1d256370a2d1ef14cc6e1bba0c31161a8e0d4559a09c10bee834625237090906848328417820e80970dc37742f860c19166c8398a543722cd06ee4c86e199e0e5f10e54f06e1bba36eb042a831541caa0e5f06ba823ac18160c1b066d8a02410f208d31358883941b861fd3043987ecc10d939eb90f58356475da0d9890f5c2514168a0d9918e54dbae1bba1fff10e583da411d20ce90574829dc199e0acf0417828bc1a5e0caf061e834f452d617b91eb58205448d626f91f664f5ae12b20a2b1b358342c79e2363894b5c9aac146e0c791235825646cd70a2b04958342c11160b8b052d827ac1862256505b1491ae16120cf314048336c15b609db06058382c1116) (ReplayFast.packedGroup 6 0xddd040c83064510143c1856895504d3820c3b041d839ec148e0ec7073383b9cd2824140b4e0c20041e120dbb04638239c12620891054883a44c7020ba106d09f30412ce0b6707b3838ec167608bb050382fec1ef6371ebe60c3c2417ba0cd335a082b7418ba0a5d069982b2412f60d7b05bd838ec1a760b3b050383a9c17f60cd904dc82ae4171a0aa3070a87ef4542231eeb5a0c334c1aba0a9d0686834cc149a0ce507518371c177208bb0483555061e4e331f059d822443f760930b4a0c3c2419a60d5d1c3754506100222a507845050615a25641049882244563e331f056e5590610020f0905ee8334c1b760bbb0fdd830ec1c760b3b073d8329c1cce08fb06638339c1e4e0add052e8317415920d3306d282a445ce2738105b8822b43f7a0cc1117082a8c2f326b80b3c0cf97cfb01478186b283e12f7030dfb06038b6bad7030dfb06038d752e7032a110fe183232c7033cb1040050e064f6a0b9ebec0c2c241bba3fe112548342c11960d6b052d824241a120af11c398212410160f0b06e48302c11160a1504158266c1ab20b59064c834e44e895a81840082f74ae0241010774827a41bd20be906bb8273c1e5e0eaf0bf687fcc4dea0d3b044389f7ca1020ad1156f542064f6a3e5f04678253c198a0d652780c2ae451423afeab80c20041e120ee104f0837841e9209d70feb9c4042fda3e5f078b934041cf20930a680c36ec3f760c3b059d83b1c1cce0f2719b98f97c1e2d710186ca8b0044ae60930a080c2f7419a6680105de8350c168608c304998263c3fe60c1d3e00839e47cbe0deea900c7e747b5e0ab51fd95f0067cbe0def051c8d8fc1cde2673069d824ec764e35af13fc5a00610020bdd187f8355416aa0a0f05af85efc3fe60c1d1f2f823bc1cf223ff856889ed41b3e0cc506b28e7fe1e123aff061d839ec1d8e2bc505268a2746f013aff8784836ec1b0e0927049885e5413ba0edd0494895546f0130ff87848a1fc1a92084f0ff98c5fa4eff0ad10698836ec3f760c3b059d83d1c1d8e0e670793827d466e5317f983f8f97c1eee363f05bb8c9fc198a27b5077b4c9fe503227b5077b835942f2a0aa51daf833da50ff37bf183fc39e412f23e5f1b1f826ba6f7f1ff3060e8334c517e2dbf05198bf7c5e352dbf995f834c44b7f080107a88330410760f3b061d822ec1c8e092706d38aabc407d32bf86dd85eec18760d3b041d8329c1a8e218c945fcec9c1076093b061d834ec1b0e09270433835ec7a7e2f5f196e4f4fe5fbe2464969fca02419b60edb06058342c1496082b04858826a5c7f20a514d74d8fe2f86081905ac820ac18560e2b06058382c16160d2b06558352c11b23b90901fc307448e93fdf971a881da5fbf0ac51daf8327a4fbf0f15064a825e4149e08191f1887ec414e2080505a74e77e10020bdd04b38f38c1c7609e906f48281c7e853adf92548342255bf3e5f04a74cb7e17ba0cd306d18300c46be3414926fc3c743fda2ee716408897c4abe331e97afc85cc158a0c1f1dafc29c414323e3099afc33347835235f87398268a7abf0f0904ee8e7e4529d255f840083d4419a20cc119588d3ba7cbf0b091254824241a120af105e0821c4781d225f840083c2417ba0da3078e87fb466ee3d7504ee8e7e4629e0cc1049383c9c1ea209a105d0830ec167617a70fdd824c415220ac9114882974122a0ae506a68e374180609a2994fc3c2413ba3e51049383c9c18760b3b073d87eec1a620b3106a88a4426e3f0cd905648239415712b1f85488947a663f08010493887bc187609a114e04947e10020f09052e831746c3e0ac906d08ea426c3f0f0905ee8334c1d220a910564839ec12f60d7b05bd83dec18760e3b069d82cec117608c7050383a9c17f60f67066c834cc13720b8d055187ef4146a31ef8fe183c3243df0f09049383c9c18760b3b073d87eec12620a91056482394452134ef8784820ec12760c3b069d836ec118e092706bd82b2415220e9d16f8824c41f1a0adc96b7c38ac4a59356f85848328411e20d5904248ea2410553e6f86ee8292c1a960c0b05858202c11360e2b074082d641ab20c191e9a4e1be1d3a0a9d0564834cc11ca3611160888a424f5f08cd059a825d2575f17d904e083762475f3711065c4f6be17da2b8096d7c3364157135af86dd8e204635d39af844e8d41a535f36af06694c6be1e122ee711728babe193a37809b57cbb9c5d8a22e49d57c297471852aaf842683b72655f0ddd040583c2c1816088b04158266c16b20d59070c8b1927e5f085b052d8302c1a163b2f844d828ac5791332f87848334c1af60b271ec0828741c3a0f5c9497c200415ea0cf50bea8ff925c5f084d04c88248411e93a2f86ac82a6463a9322f86ee8202c1e160c0b0445820ac10b6099b1d8c82d62405f0c0b06858202c12960a2b104d4ef3e69aa2acc95e7c34ec7ded33cf9ef08c43a479f31c910048a02457ba2edc92e7c34c4739f1fa106604a73e7b9a080098e7c7e7467a921cf844d8336c4cc92ecf84e083c841d0126cf85a58232c15960c0b06858222c1056085b054d8276c619d28cf85218e3a2619f280906b182d8c1bba22d91eac49d3e1ace394e9da7c200417ba0cf5057a826d41d6a0bd5119683302729f2c0114f34a53e67020edc98a7c3b1c138e0c3b071d8249c12ce36f89d27cf78410620b0914c085e44581e25c918108a83a709f0bdd07538319c732a2e3506c98a4a41ea5278f866d82b6c1db60c0b07058342c1b96082b0fe58242c153625c91a4d4863e711e2809066d83b6c13b60c0b06858222c1316090b0565830c44a1e08309c47c978c186208311b878972457ba3b3c9b87c2a6c13360d0b04458232c1e16250e9e87c3b74724a0ab89a87c351c72ed250f8584830443fc228389887c20c4161229810bc88b03c4b922c291507cff44630208489107c38e414293c0f9eac82122581f0b09054d8266c1a16088b046583c2c1092318107404dfde1152365893fbc226c1536099b06058342c11160a4b046583c2c44e539f785ee8334c1226)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5009b17883adcdfe1400987849ffc61af60b271e6e5bfc65a7e678106ee834dcade208f913fb99ac41e6e0d651daf9d7c4121225a906a583a0416160e2b181a5d7c61ee269f106508d5bc1ab20c7110545a7c61d02080b137a8302c1a76082b068383a1c1ab20f79058c82e12ade30b37137a82c4c1a760ea7063383d4c5c6a52f199af826dac5e32d3f05668cf3c431e777113678978c1816278f040597dc2f1e30d0b05c582f42d1e30cb3050a523c614960d4b060582c2c10160e2b1c1a57dc611a6359b12e98c622eee30b0904c58292c1862083106848242413920ec10590822a46b81437185258252c18160d0b05a582e2c6b35557186898384c6ab94571840082f7412aa0d55047a824fae2e30af521e8833d2c2e3080105ee83ba413d20de905f4839dc1d9e0b2f0557829041c6e0c7907a2921c41a2a0f15169f951c4cf027ab104a7829e4149d547185a7961c4129e0acd1d27561c614724cb11a2c521c65a7e75b12dd889fdccf0266b104a78233c1aca179506c3830ec180e39651b8456ec6169e2a993ed88253c75be1fb13a5882012fb630ce517cd834ec110e3298bad8c3854b9620b4f13fb9eac4149e0ea510b0834ec1d0e66b1046782e141ee2090912d48352c75c23834b358c8ab4655e6320bd58c7fa416b23e311eac820ac14e20c0b1f378202c44e55cb185528293c99630acd10c75d2c6500e0886aa58c200417ba0dd13088954c413d20de9073b83b3c165e0aaf07c087f3c145a0f45043c8b4fcd6620e7904a796a04fb016b31a19883314158a08cf259082d3a8663678104a79d4c41aca27b504675d4c615a24f00aa98d44c4101e0c8f06c78383c145a0f45043c98082a263080105ee91c44a4620d5505aa8257c1d7e3b9d07a2821e45a7e4a3111ff9c8c294630e793918d9e0411dd5231bb6882914192a51d105169ea44a8614c31844d828ac4a59543192ca882941a76093b06a39cf449063080107848334c5dce22e5052e831741a66099d0564839ec18760ebb06dd82cc41a6231a517175cf461002682137888ca7a87a3080105ee83ad470e96dd186ac82d6415320e99186a5974610020bdd101f8b8d41d6a09b51bba82bd2a3a30f5f063f821e4198a0ac505cf92c84123d76d187a2821e4bf227f9107af831fc88a20cef073c8b4fc69a23dcb154d82b441a7609fb074390544d8a247510415838ac18160b0b05a58352c12120d0907b898584173e0cf107788d8d410e20e80a3a8c20041ab2252d058c82e7c1aca61611d7f8268418760cc1073d833ec180e0e6707739ee041e220bb92250824c41d46271d1b529f28282a30b0904058242c4b520c0b068583dc41496082b04b58232cc2c20d5905cf82c141a120cf1050a837246c696c51844d8302c1496082b104d59146ef824c20a228d9e04f0a32809066d83b6c18160d0b04158242c80a30a9b15e45fe46145a2074afc8d9e44ef22459107af5de465a7e4591063f59e46f3220e7904bc9124487220b4d31c899e04eb216391995383d7a87234d9106b7836bcb52232f0a6c8d5644eb2345910677556468b2223cf043751646145a32a6bcc8cac6c1ebe0c7f38c85264657ba317cb8c8c3c2469a222e5052e8317453e2438111ce82b24cf02255516a6833baf5233dcb1d9356a4610b60a5b2548c302c1a16080b1d9758a461bba08d30be18370c1d860f590fe982af419322db8a248d7a8457617891846985f0c14c60b231a6087f4c64ea0c19045282fd43fb16f11874e82c34112234e112e7823d28e230ddd04698238c1dc60bbf073f828b45d360a45064a821e4198a0ac5062f8227cccc22f7d05f7825bca2223b27173e824eaa22332bf10c2584461bba0bdd04698334c3ffe1fb521d083d8c11c60ce3057183b8c17a617d306eb85f5c1b1e0f8f0557830fc177e08ff0bff838f413a609ff06b4917842f720d95064a825e44d52096f0ff683d14ccc22f7d062f8227c55360d3b0be38289c18ce1fcd371082c4c1aa60f53155082e4c132608fd04968fcb41a6565e1861689d3a8bc30f45043c87fcc3fda53a1233097a84199a6ae13bd09c184126a0975047583bac18160b0b04058352c7d956ae18fe68f72c600e0d3b07438319cc4c20c5f35b0896a4dc425e210493830ec1e8e0ec723b08200465aa0e35045a83a04158224df0660827d4a442702104c996d828ec30b6507b296d8686c20f08b5b0c3c241ee26d6105b283d9486c36e212f108c5b472c16d61878482bc413e26e212f108249c1876229106248a2744cb2099329105858615a20d6517948ebfc682a0c3b04c98a274452166618bd298e828cc30cc505628317c113e5ea1066695184c4c30df137d085e9412126fa1052582f946ced5461bbd09c18419e225810692831c471ee17f8b830c24244b520d4b0585838ac1dd64ba0b7d0c24246d560c84bbd0c2d2c11960c0b0685820ac11d6090b25d0cbe544f5e0e80a9d0cd734535d63a1878c8a5a287430ddd04699948414860e43066b8323c10f20f4506668398c10b60a5b06058342c1016094b0575893f2bd43085b10178296a9d4366a11ff083794445166a1840c8aebc2fca0b58ad50c377419320899055e9cf047ea2089aa150c3c641ab17ca186dd87eec18760b3b07338211c6eee1794a250c3c2419a637770bca83a94134a0ac90699825741d46086907b982ee444f20d851fd259c863ffe0cc5056285e7c1a3e4b2191568cabc4fee63219296838ac16160d4b11395b48618e20d08a690c3c241cd20c69056459486af82335ea290c20041e120ad115e2824c462da082105648330417427020af10c871419a56e2187848399c1ece0c3b045d8249c1ef65a21876e8babc13b94a2192328b694760152218400826841b420c44be10c384c7ce15c21840085e845ec14c21a1e08f57ae8430d4b04958826ac8430d5905ac8e704193273c0b410c2cc45162329eb810c334414ba0a4cb010c2c2411620cb1075882a3c171e3d8cbbe0c2b44aa8157c186668e8cacf83089b04cd8302c1116082b07858df82e783) (ReplayFast.packedGroup 6 0x93b076e82774dbb20981063085e84b84208f50518825e4e3b16dd9840085fc419820b6d1d5859766639e17f0a2ecd3b641b2a0d15064a90764a3b171d9858682642a3b3246515428219a83b324653f6cc319c1a760b2711d253b661e1252d9041d830ec1b7608270598889c412520c2905d654b663fe670d8b16cc20041c8e094706a3830ec1c760d3b061385eec1a620b3128a0824841c4217acb86ccec041a760d47051392884122a575919d28e694b6b1575986988200445ca084d329456d66193a2964b5acc320c12a54b59840082bd419ea09211ce750d665c6a7170beacc2f7410760f3b13ca830ec11760e4706d38b8d415ea0cf505ea82c0c3f79515985688d3441a614159bb2c9f96613da0e0eaf2ccfcbcc1516e59a094881a29cb353a906ee5d966d3526a58ab2cc5e941e320a1507928249476d16a598ff99096413da0f5ea92cc5f0c93220b62a12cdefa4169a545904f6831fa98b32aa904bc9baa2a8b309ed06ee9c1642fba77e9342cc3264d6520d58b82cc3774f9326da9055e82d641ab2089b064d82a6c18160e0b06858292c12d60beb042d83a2c1d560b2b06f59dfa4cf8239c1078c96a8413820bc1050c87f046cfa086f07ac82024123e0aa52d4c85e8c159a0b0904db825e453e2179505d283d34475d5a9984698c9c414c60f23069c83bd4ea520a14be4cc21f4f1320b59070c8247c158a4009069d8e832f13308d30415830ac14560e2b06058382c1a160b0b040582a2c16960d2b05558226c19b60cab06cd82f6c1ad60a5b06a59dfa4159a09b72c0c82e7c198a7e19044c83a0412320ec3053182c8c1a721fd3050a83b5411660d7cbf0cd3864158609c31ee25386611a60a63061182c8c1e461fd305998d41c69120d3b155087f8c89527891043783d6464720979129c83944414a0f291da25606611a60f190bd282854dfd21fd3140282c8c62220a62b7f4c8404114a3858bbf4c33bc8fd20acd04db51fa61cf22e3ebdf4c2c2411a609ed063f88f64e2d2322f23b48af7410de52e90415828ac1c560c0b068582c2c1696089b066d835ac14b60d4b16e082d8c1ac62a813cb487f4c136e0c730618820c4142a0bc91b1a8dfdc687152e986ee82d641ab2392d13c885fa41cfa0e1905cf83a0416c6367d048f8226419420a5b0552833bc1a160a7906b28252c6c6208090fd882c4c1409476986ee8234cdb520abd05ac8356411360c0b04b58216c16c60d633de4826dcf2d22351069c9a3c2f2d30cef073c85f0c5ee6086eb8b4c37742fba486906b18b39410b60c5b052d96a4493220c0b07058342c19de086f0be58226c17960a2b053c82d641ab2252d198d9bca4173e09b71b3e8247c1aca0aa51ab9521a61bba17fd06ac820ac14560c0b06858226c14b62ea51a9e55ea61bba17fd04018266459ca20e5053a87f041d0153a984058b39445320c0b0bfe8b082db530ddd0415828ac18160d0b044d8296c57620abcb4d4c27b41cfd49a9840485fe419e20d2512c0506a614e21ff8bf54c2a641de223e4b754d3a8414dd4ea9856283314163e3b1b0fcf51aa63fe67aa985e694aa2b5530aa51c308e13a9553252d1c1a87fbaa553400914cb834ec1a8e0ea732e85b2a64b2a0d3b049d914a2a9530bc116d8592a6f45208d2a254c2c2411a609e5063282994109232270fe9582a616c6228107618370c47a96f29959a837729e53080105ee87f54106a1fbd066083b446b496b298415828ac18160d0b069582aac11360cdb052d98a445c717529855983832aa530cf906bc594a675623f90a294c351c414a4830ac94cb70412a1692986ac9ef2416b171298ff9952c4d791612984f29e522825334b33fc48a02419b609db06058222c13160acb1acd5e8a616960acb18968302c1116085b04ed8ee928453096b2548835aab8536fc90740828ac12560d0b044582e2c13d62ab8ac14caf84756623d910c789e3c50116029866d8b2b41db57fc9876d8342c4fb96fc985ac83564f7920b8b068582bac43b97bc986188bb3c10616bc9846999524148a56c90be98363c10ee0c79066282b1418be089f1daf9c724745e0e8107158cfc4e81171c984058242c4b520c0b0685833c4149608cb369089602ad930879216482d34c59272c9073b8203cc04172c98566822dcd69162c9856685eda85930ddd04699632414860e43064785edc1cc6085b138893622b1930b0904699ed241b8a0bc504fb83314158a0a9f040f8cabc76be0e81077882a6478717b49bea494624d6930cc5056283cdc96420b36b1a4ccbdc7aea2e34bea4c2c2411620cb1055888e34771a2e94b2a4d9a24169a7e48bca4c2c2411a60a150fd28219410921fd3068e8a0c2fc937649063c821dc2f6e4388bb24c2c24949208b1065882e24191e0d8f15265292611a65c49242485f4c10ee0f452884571261bba08d305218390c2f6e0e63042d8302c10160f4526c452126c7120815202482f34e3114049a1c49fe2611a634b325c48302c1316085b1acd82d8c1596312d06e18944297130b4b066d97dc2a7130bcd0fe758e26fb12438985e694bc2fb130bcd38c494622db133bd906d75362614b6095b06858222c1296084b34c456626439e0d62b4c4c2424f9120d08b8c4cc86c1ebd5189bbb88302c10160b4b066d8a024bee14e8999578c0e4446a0e80b344d85c4d5127b08bd44c3a9c18ce36f4b544c27dc12be09df0fef822dc18f24c88be44c30c410620ec11c9853226e112335f07af5522611d60eeb04f58302c1616088b04059d082e1130f0907a29fc241a767ff0bf84c3a9c18ce3995171a83d4c7d6a0d932384c264c73ed7b09be848203c191e0d8f041b831e41e8a6020a184c3b347ee57d0987a29a422ba130f8705938da841dba0f0906698be6c42c20b731dbc5a426ac120877063c94426159a777106058202c169643711acd8a2a44135560986ee8234c98120a43072185edc18f25ea105668398ac4130b4b04658302c1a16082b14565302610f25008ba04c2c241a1209090590832846ade0d5904e49e3c41455)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe0f063f95294136d73e58618820c453020811050885e446b816de585ee955c419a575e5958d8395c1c1e0c7f07a294e84e3ca1fcd37105c796c4ca5ee506779bb949cb27da4af72d5b94ddcb3a9b2772c3a9c18ce4464ab72d3964d2ca2809292c821bcb9ca0d3b07c382b9cba1237b3317c9dd92b9cb0c670fe68234c86ca7765044d98be418160dc3042d87f4c15a25e2106b185ecc124e0c232db0830ec755d7765a5b28296c1a160a2b12968e0d4864a0b9ea5b2c358c16c60ec306e18d4f286cb0f0906c38311c7a0a0c3b045d839ec114e09dd076e8327471e9696585ee8334c19b60edb30148302c1a160b9f04158216c15360d6505ac835645c366f2904378247c154a68650bca58996cbc20c2d1eba834ec18ce4465272c94e94c8a20ceea232c320c4eb9786587538319c4eb9686586c382e1c1f0e1fad061d838ec1a760bc706138319c1626092d06a98aa841ea60993047e8c2b2974b1fb5066690e92a74b5da5271258e968b4a0b58a1d2df3e4f3497da5af2c9769650120cdb076d8302c1a16082b202851696af525cf8bcd2c27b417067128b4d2c265c1d9e095f2f5283d7ca5f209ed389457a96179a56a4b752d91e43f794ea5a744923c45eed56a5ae8499a961a760ea73d52dea24732a6e2119ae52a9612d60d6b06058342c10164c30be52d39649c495ca59d138234ad94b0ecd31dc5329682b27128ba52c2b34a94b53452a5c89722894b67250be75e296149629d332fc5a296159664a904458276c501160a5866982274193a457906995bc9618f24cb8a792c2b44d649772586048d124ba496725840b824bc115e0b8325925ac963f9a0d30a592c27b466bd7325af9c831daa64b4cb90fe6838da864b0d65153c8247aba4b0b090458832c486120836aa92c7ffc924a0bb7076683d1413da5828a492c37449671712584698285414ca1fd305e18298c6ad234c0a712c234c7e5e422905b18358c4502092331128aa0419666da918185889611a61fd33fe488f52b84b6f452a12930968d520b9523fc550963ffe73c5064a82a54a68a0bb733e29ff141b760c3b065390d62ff8b0d31059892b1496b20d7b17848b8d2cf8b0e4706a3830ec1a760e7b0bdd92b12e78b68c5046987ffcbe8a0bb72e628329c1d4e0c3b069d836ec1af64ac5073c825e41dde0c6f2d48908a42f860a6305919908440120c2b359487f4c1c1608a506558d6444ad14ac5840083c241a620b31066883d446ae15cc5971a9c5c41c8e0b47061d82cec1cce0a671bbb89d72d18b1fff05ca8fbdc1a760d7b269082edcbe8b0acd3fc45bd1610760f3b061d822ec1c8e0da705ee8b8d419ea0af5075a89752a68b0acd209458d1617ba2e351bbb8e4d44f296d45b0148a0229a8b0a71063883a0410920a990fd28f0e415f20a14a4a2c97241d06089b064d82a6c13360c0b07058342c11160a4b0415825ac10d608cb076d83c2c50126445040483bc419e230d510209311614b20d25058282852c88b0b090538831c41d020849054c8ad641df20a58b022dde14aff20d9706fb8357c10f26b84bbc2c2b3c105e1ff33dfc966e4152a2bceb5c2c3c2419a60f452bfc83324104a0a2505ef830fc3fe6428533428bbdc5c6a0ca7061d8249c98094985873c82dbae30b0d4b040483bc419e20e810424828641a4a0a150482837e2cd0b083b079d830ec11760e4706d38b8d415ea17d51da750a1617ba0a9504ca9f5647dee0d3b070382c9cea0a0c8312e48226c18160a4b375c8391c128e0b47061d838ec16760bc706538309c14ce0f5305a983c741baa09130fd687ef4125a0d9306d683a7c3f622b16ba82d30147fbe2e3507238251c168e0c3b071d82cec178e0c27053383d4c16a60bdd078e8375412261fad0fde824b41e060d0306c9836b41d720e9f0fd8916e41be224a904045301610020ca704d3830ec16760e47041387f1c1e3a0dd50fd69d7e411ea092d06c6826d41b5a3fb93cfc55fe63fe67bf923fcc2a549cf17bf987848334cc6920a1d04ee8249c164e0c3b069d820ec194e0d471fef5d7e611ba0b9507ae597e614966ab904a55e7e61e3a0dd504468231c198e0ac7061d838ec1a760bc706538251c144e2a77057a59be611a608eb107882baab5f30b090469827142f8a6d88a97cc2e0c1ebd62f9844d89b9415357cf9ad5c8395ab9f30cdb056d83b6c18160e0b0685820ac3f960a9b05ac835646792787906cc583e617060e7ea07cc20ac18560e2b06058382c1616080b05a587eac2f560d4b24d49faa44dd9737984058282c12160c0b07058342c14960bab04358232c6d5249a8a2bcc3c241cce0f67061d822ec124e0f7b1398585e618320819119a5f9e61a76350eaf3cc242472ba0d08a73ccfbdc1a76332eab3cc2a54ccf33d81199783dec1a7608bb07538e654f512627987b38cd7284f30d693e3cc9bd41a76093b06a383a9c764e218cb23cc244c184217acbc3cc37741d420999053a825f415795079a75c83d1417060a39295c8216c18b60a5b04ad8302c1c160d0b044585f2c17960a2b04258ef3ac7730f4505c1827b4bb7354893bb8835d4181639510405970a28b730b6f0577966e6665e274eb4dcced64161149b9874287eac10d60c0b0705825ac15b62198b75cc2734525d4eb986ee8234c167a0a4307218c12413dd5ab985c1902e2d5730c0b06858296cb31152b986ee8a33c11a542b99c6a8ae92f9730bdd04898df542f594cb9a09489e24a973089b054d8266c18160d0b04458262c11960f0b1acd582e61706093ea05cc335c1bae3a32af9cc2f7419a609e306f182f8c195e0dbf399c825fc17064b3984f698442e6730f0922ec958e41c8e0d47061d834ec10f60e7b071385eec164e7139316c82b241b2a28b8b89cc20041e120c4932ec85e84b8420a3106ca824a413b956398ff9948e4fdb258391d808e6941a760a272dac548e61e12683906d482ea41dba0b270793834ec16760c670fdd834c4b0730c9506a95a0e610020f090564839ec12f60d7b061d838ec1a760ebb06dd8249c18f6) (ReplayFast.packedGroup 6 0x3c393de482fe2f65b7c79045b9b74410560a2b06058342c1516089b05c5820c41be221691e1c93a9415320950bc96c2c24e94a08b106588240415127a14b096c3d14e119412d9ec091dd2fc5b0c0f07479d292dc5b0801078487ffcde9a0ee104f0837841e920a17062b8235c1b020c410ff982f3411a60cd330e68320c5c6a0ca70753830ec1a760cbb06dd8249c10ce0d6704b0835a412620979076e827741cf20d1706ce83c5c40124229321096a445012082b06158302c1c16089b0bed832ace24a09e5045287f4c2f660b230539834cc1e262a54b0e6c334c859a0ca7055383a9c18760e3b069d8219c138e0d6705a983d4c51ee0a130699839cc129942cdba5282f9c1ad234d922669d336f51254cd869d99336735e36a0a266c2f74142609130fde8d41c1a76399519ae90336160627d5065683dd2de9b0cd30fff90d343fe60bf304f9828bc1dbe0f3f06998359c1a76093b35c650d361e120cd33bc695134d89a082506128357c1c92694d3a52832dad29b3b270530835a410760a3b13ca830ec1c760f1306c3831ec1df60a8710b9839e416de424d074f85e941e323ba912c2509361b260b93042c8e022d89b0bcd2b3c9d136cd4a4008aa26c37741ed208e9056792134e09a0a36a426c28b49f19704d85e6959e4dcea0acd3dda8dca414f20e4ea7c6c35a440e9778d8fff828bc1dbe0f3f0fff95634d71b3b2725c6dd294176d738d872382d1c18760b3b06538399c14ce0b5336f283d4aab1b093b079d834ec11760d6706d38dddc5c6a50f4a8c6c2c243ffe0cc5056285e7c1a3e6029255288ab4dba20e2b0585837c41a9608093646831c463c9628d866282b1495517c8d9a6897092b91b37771f7b5b23611a61fff05628347cdba221010fe98224c5b59688d8fff9549410fd708dba5282f343fe6770d069d83a9cea1a6df53d525dc36665e26f4ab86c318cf0a1670d869d83a9c5c6a660cad86c34ec1d4e750ca586c377411a60e4304a183a3c165e0ebf0fee828f4d219750d854a8f604f512399507bd822ecc4f1690d86fa82b3497ea52b91e648320c17ca1fe53006827bccc1a47f93d5459836acf2080105ee8a65c4dea6e21069d978841a8e17c7051383a9c124e0c3b07a383b1c13ea4f2907ba82e84156a0eb50660824b4dd49600db9f28262c1b160c0b070582aac135622290bd5822e414e20a19078c8f5ca97eb085b04ad8302c1116080b05a58212c6b356df586ee8234c117a08e3067183b8c158a0cc5044f8317c81f20acd237a8202c121670f506058342c3f4a098b04659a6e28deb43712e7a8262c1b160c0b070582d2c3f5617ab3222926a2b9eb0c311acd820441e960e810705821acfd5178f599bb8f5d4b3722e353f3c5c3d6e6f271c8a87ac20ec12760f3b13ca830ec1a7608bb04338359c1b4e3b5ca3bac3774dcea5db50fca8215418aa0a55072a87e5c3fee0bcf072f832fc14020d01041e824f410f25e75055b8ac6c1c7e0ccd1b73585d6181608eb04f6839d2bceb0acd1b735b9d61bba0b6907b4823a4102e0a7706678373c125e44a5158d828dc18f20bcd2e84834ecf512399507a287f8c1e260a590415830ac14560c0b07058342c16961fab066d82f6c1ad62809050999f941e9e09131a445eed6159a0f45052c820ac14560c0b068582d2c1716219aaedac21e4db6b080105ee9a694e26a095506aa82d541eaa0857040783afc10820e41305a82d34ba120d3b06a38289c199a0f090669824fc1eea0c8329a283adc86ca6e211056978841a660927062e830ec1cf60ec738108313415920d73064e85e5414520dacb05ad34d4e25234b304f68334c127e0bcd2e84834ec15760d470513915c412c20f453ed2823bc15a239ff10569b88463414d358641964d4ba120d3b06a383dd4c17159358fe683adcde4a2a88b89ac200417ba5b950774827a41bd20be9060b839dc165e0a4104de9b0d4169a1fcd071b9bc94a7115235a99294e22c46b0b830fe7828b4a94a0e36b61ad74241a760a7b044383a1c3f4e0c67241a9e6943f9d4835878483d14fbaa2809066d83b6c18160d0b04158242c153625c915e4980a4129e08cf06b297754170a0ba906d48f43afbab74a536ea577561aca2b08b6eac38dcb3aa5554baeac292c1a960c0b05858202c5add59d5866991154129e7f55046790b54ddaa0c832fca83d4addab08d3066996a44dc424cd5069997354166627dd07618342c14c60edb1f0850b5613260f6507c2573561bba6859055e5335619a6089b33e08302c1056642105ac8293c14320b4f05528c4a4f8420c04bfaac3c6477526b5506ac980a4954a5a9104158302c1a565818b5aac320c4b920b53044d83a6c1e260c0b0585820ac12d60dab3bca5555619a6545506418972416a60f53044d8326c1d360f1306058382c1616082b04b5821ac1b565c5504a78cc9464aa0e671cef830ec1aca09270bc99829413b95c5586699de54119e09932fca55156f94a094f222ac334c15a2753106b28339411ca0bf127ca89b1c85725f9585099b8841a654f9590f78f57aef2b0f190bd28221414b25529050a56e56974a661505a6974241a76093b055d827ec1d0e0ea7063382b34f32a0e57158d8379af32b7aa50707831fc136e0f45254a8318c50120cdb076d8302c1a16082b048582a6c57920cef23f482b448ea14a95b14a882949dca4ca4b14ac37d416120f09370a90d94dc425e213c328249c1e4e0c3b059d839ec1e8e0ec70bd387eec13ea452106778cb7c845224a9348a82e7c8ec2179507128285418ca75151614821241d920ac91148836a414ba094cba8ad9f0450ba0ac1076483584b8422290b48ac37c42f4a5659078c8202478720a15057c8e162dc2b6e21223253856161276158458832c410116615baf297a94f7c97a1587a288f641012083105258252c18160d0b05458226c19b60a5b12e49e294b251641585848377411a60a15063282994895208490fe9831f412220d1d1b00820a4a952090cabf2d9114562d67e5b094896128fcb0eed2f3c5ef961cae)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacf3d54828bad0871fff20218235ca0870edf3021c3cfc89054043840083c24b7060ee104f083d2418ae6783ba5282f9cc0060a30adc1d4ff41abe52a8a5c1c7ffc3fce0df71aa683c3a87070a2d05f39b60abb070bcd2d415b60e146e0ab706f3820dc10ee17b729fe5e60e16125e830458832c41b120d8f048082a24f42a0836af41dda0c1bae4e83b096821daed070b0929fe83d8411c233d906f356a0e3ffe0aff04ff83d5c1e1e0a2f056f83cfc2f9a0bb72641c31e4e94974838fff821e4a94a39d4a241c7ffc1e8a5d0304798a02419b60edb06058342c1056090b054d89724e94a0bb7314687ffc7dee4ffd3001834ec1af64d2115e483bbc1cf23478ae81c7ffce94a0bb70fff9240c198a0ac50bcf8347c928a7c8ca481d3ff4c0064e03370182e549a423a791f7b5b80ecf8a7fc4a701c20043ffe0d9504bc839e418de0eef0be196174190625c9044d8302c105608ab04b59a00c1a3e738d067a82bd4136a083506605a00e3fd2092530768883c14b1600386dd85eec18760d3b0733972329ffb083b049d83cec18760d3b045d8391c10ce0d6706d398d12a7fb52fd0fdf95bf4179a639d049382c9c1e4e0c3b069d82cec10760ca706a387eece94a0db706b487fcc7dee2e35064a82cc496b20d30ab7ed1bf4145a72fca37ed8e74124e0c3b041d8ec9ce5fb74a506db54bf61e120cd32a1e87f14104a0a25046f98af4169a0f4d0566832dc1ad20f4524be8ec9c14c20a3b071d83bec140e657d35be89724de9a0cc5056283a7cdd5a0c1eb5bedbd34192a0cc5056283a7c183e62ed05b782b4415720db9055183162cafb280906319bd34c0520cc5074f525f61a5a7e7d047995c34930a53bcbf3ed9ef419061ff329de832541cf23ef705b7834ec164e22c504ee93ef498fa0c3b07238219c15ea0cad07a9531f617ba083b05e38329ce2e2092d04a382d1c1c760b3b06138299cfeaa0b533e5c8d7241d3d4fbd875682ab45eaa0f52b3ded2ef41cf2097905b79bb74175d4bbd869687fcca77b32bf279282cc41a620b6f05f083d14ae1a25bf0560820d45e720baf0be196174190625c906c182bd411360a9b06a38302c1a160d3b07b582fac1bd60b2704ea83bd413ba091d070658af6967a08f305f287f94102a280916cc8336c1db60c0b0685820ac12160a9b12e49a4a4196e0d6905168a26cdc5a3ef7069d83e1c2f2a0979073c82ebc479e0b6ea59ec7fcc1e8a54a5065b835a4145a59ad291e9b8b47dee0d3b07c385e5412f20e7905d782dbc2f86525912e48360c11360a9b06058342c1d9608ab04b583dac17d6085b06ed8232c1db677aca91ec3314158a0e9f060f9bab44b924b651ab08e0d2a87b4d9d2c1e82f34e94a28d4ac1edab741e8a74a504db835a49dba77dca01ec202419e20ef104248c354988977ddb8949877416121ff32eda83314158a0b9f048f906b4954a6dd11957820acbeba0c0b063887fc414e21fab042483a043f4a0a99050a82be41e0961dd84bc839e410de0cef376ec5f0cb0b94edd92e487fcc935a2a9b069d83a9c18ce6e14b56ec3d14c25a4c2535ae87fccdc5a0cc505629e3d4a1ba7a91079b82cdc80120d3b075398bb45c6a660d069b543764b927c79079b9bab4166d5f5d858492a94dba232af0615838ac1c160b0b0bd59c612d6bb0b952b3c52d7610020bdd0fff825541aaa0f5505af82cfc117e093f26ce83d14e94a0eb71dce835a43fe67c5d0477839e4db6a0cc505628367c1c3e6ead12e49d75455360d3b06a38289c1be20f7504048394c84bb1fb10bd65f176f73a5db504bc87ebc2f86585d064183dd475360d46ac2ec234cb522422910049908414c6082b061582c8c18160e0b0fe98226c195608a538925ee76198a0ac506cf8387cdd5a25c9317658e761e120cd3050e83874ebf16d9d85ca8ccba9b3b08f3040a8a02419b60edb06058342c1056090b054d82f7419a6749d06a182d0c118625c915e4894b4706a0b5906ac837bc10be0f1f0bf482c64b23a0d650737829e4154a24a1041c5d27617ba0cd33b8e8378c2fc625c915e4894b4706a0d590bf78297c6cfa0b1923c089acc48c9771d92e49e4745792252d1c1a82d641ab2367d2c8e99474e94a206904db83adc1e6e0b3720968e9e4709d651d86b48dea48ee9791d84f68b4fab23b617906ee5a47610020bdd0fff823041dd209e906f482fa41c2e0d7704e7830bc1c5e0f2f075782904137a6c1d06769f074183a65210fe75f07617060c1d0fe75b076161255ed12e483a0c11360c9b054d8266c18160e0b06858222c1496082b05d5821ac11960f0b3af6913b4148a0cc505628233c169e64450404833c41de20849186a8349414b20d0506fc5d7b6169a6234aaf6d67b4169a5234a2f6c35644a5a63a4acf6d13b4148a0c95054a83a54122a0cc505628233c169e6d4531768253ce94a0e37371082b4415720c07061d8249cbc4162ed8bd283c648452210106ac8285410560925060588f1289db1ff3207685ee418f2477506b4838daa1db0ecd2a52583b6124a3076a076dd2941c6e0d69361a834541e2a0979073c8293c129e0f45313695c3455360d3b044383a1c18ce716d07a98301419060b4f211482494142a17a5046790b54dda9716dbf368294c1f0a7f5504675f9b619a60b53078982c4c14266e2105a7834cc124a0993046785e941e320df124dc589b6f8da45ad06335f1b6479e0c8312e483d4c16a6089b064d82a6c1d360f1306058382c1a160b0b0415825ac10d60edb06d58a024b8a977ad84b199054114a2350a3d6c3314158a0ef7067b9bab44b924aa93014828ac50120d0b052d92d929b5b0f453cd682b14f51245ad869d9dc32f35b4b0d058f566b61e162c391a59526b6198a0ac505cf9bab4123d41ad84658ce7445595ead9ab092d92dd5b089b064d82a6c13360c0b07058342c11160a4b0415821ac11960f0b2bf250ab6148a0a95066282b14153e081f3d968360c4b92089b04cd8302c1116098b052582eac1ab60f0b27969f1e4116d4f2da3f2837c41026) (ReplayFast.packedGroup 6 0x57738ff9830741e8a32ab382656dce102a280926718336c198a0c0b04cf820ac85415d73b29087ffc9ce617e7060b8365c10ae0d5707ab82b5c17ae0e57205c87fcc183a0b4d05669b9ce84f20de6a739c20041e120bdd0fff9d2ccd23a4b3333d983d0413620db105d885ec41a920b4904478263c109e1ff3060e9d294cfa677d30516993341a7627b507438289c1d4e0c67077b833146daa7cb90fde59ece3ffe4bb3045f826fc2f7e4d52a5d9c2f7419a61fff3e598350c16860f430461838cc12660eff0ff983074e94a1fb706b4828b4f5663b2733c089ed414760def042f838ec1cf20ad106b28281c1b717ab3a159839bc2f86585d06f7839e46b5e5158a159c25e486c57cb38669932cc18666d32a659decccda6574b3858487ffc1e6208b1065883ac41cee0df704078343c1e1e0a8f05c78383c3fe60c1d38948f6341ad20b4d3cc15ecce3ffe409306bf5acce96ba53fca599c7ffc10fe093f053f87efc121e097f3f695b4cee94a1fff389982d7c1dbe0a3f065b9d74cc2220c1d25b15c4ce17ba0cd30fff9f0cc2f7a09e306f1837fc18ee1ff33088825fc183a76631d9389ed410760a5f061d833145ae57c338fff9e0cca7a66dd33088822fcd11a081d25e95e0ce3ffe77d3045f82edcd11a61112690835ec1a76093b1d9382074eec577d386b499f4aafa709d7336959f4e186e0c77075b9d74c3f6a4092a5e9dd98cce426e2ca9e9c7ffc176e0c37063b87edcdba7712926e9c3074eba76521049f829fc11be1fbf0fe78395cfda60c7904db835a43fda7128bf69c7fb4a5f95ed3b4528d2ccbca54ed38584822c419627724b369c20043ffe0d4105a082d843fce0b97046b83b5c2fae1fd70ff6821e4f6a60b4d226983b348ea544d385848255cfb460f45371683314158a0e97064b92a94c05241ad19578a024aea75f5d1639935128ea74b3905f35ed4ed14a34b32f29827b443957353baa98295c101e0a0f04df85efcdaa7093f26a9c5fb496b97553af2983cc43fce0df7068782a3c171e0e0f0bf687fccf25a08373f29d0e0c84f15e53840083c24bc265b9304d885ec41a920b4904c78213c121e5f45061b835a4145a0c1d07a29f694a4b20f77372c82ddc3fe647ad140c9de4c1dee0d650bca82694504e0a2706338e654f9723488bbc9d1e4caf270cf705899d3328f273a2f375697ab2b7270bdd066987fccfd260d4305a183d0c11860e3304998275c14fe0c1d2fa287edc1ad20a2d20c99438c1cf20def07a29f69283270f4534895fa4e10020f09384983b8413c20de107a4823243fae0957060e97d1417ce438306b483d14fb4a5259078b9b96412620dbb0fdd830ec16760ec7073383c9c66e57093bf89833fcc1271fbf2049c3074a7f97f1385ee8334c3fda4b632a1e9bd8c13c60de305f1825fc82520c771d93820ec1e8a0c3b04138219c48ca0953066282b1416ea0a5f064f9644e84ba5f5cb489cec9c12760d3b3ed2949641bde206918b95784e11e60be50ff28205450122d99066d82b6c1db60c0b07058342c1b96082b042d87f2c153647e304c78213c121e0c1d2094830dc1ad254c33ed2980a416b20d591c1a83ddc1dee591d194d833dcafc70d652d5482dda8fc76be304ab87fb4dbc56be3878483074dbc608c904eb87f5cecc6249b37165b78e96c65b6326ce5d78e3ffe0eff06ff8235c1e1e088f0717822fc1afe74e3040a8a02419b60edb06058342c105608eb054d9738c3f6a42e3169f980a4706a0ced1b3e9de3285c7776306768b4fab9c71fff22f6821fa99c76e2d3b315d38ed11a70e307a294634dc5a0ced2f509b14496c970e3840e9fd8aa1c70f45292c90d8c1cdd7f63b44687ed4eec56f63a9fe9d98c12fd77638fff83bfc1bfe0d7f3231821fab6c70f7f067f94ff296c71fff076f85f7c147e58c2a1b1c3c249ac637390624889c29ac7080118d2836ec17760c3b071d839ec1d8e1ffb18d782c54112a22b9061c83304192229cf11485d98e19a61fff323183d8c14660bd70feb82e3c109e0caf041f836fc17fe0dff2641831dc145a0d692f9c5918e3ffe5d83283183b14172e0bf7261282b7aa0c70ddd046987ffcfb4608bd065e82f4c1bae17d706c783e3c187e09ff043c94e8c1ad24e82a9d1c7fccc25a7c79043b5f68e3ffe65a3076b83a3c17be4c25057f5968e3ffe4823047982054182a2809066d83b6c18160d0b0525820ac12160a9b2d518365c2f2e17f72c6183b7ab5470ddd2a119448cd6467ca307b4823a414b17ca3af919fc8c4b9264a305849d854b14564a385b0902e4c08a4742ac51c20041e12749d07708926cc0060b3136115fc8e18ae7aa8af91c2a541ad25723062b999e2ae473ef7069d9b67416c21fe736115ac8e1e6217e704bb8303ccd8625c931468a0645792252d07bb82d641ab23835077b9647419ee0d65153c82ddaa2470995064a9308cb4460f310bf38303c4b922bc907bb9d2941cf20c36ad11d288c18ae52a8a511c20041e127aa905b083b8413c21fe733c15b08ee94a0be6a611c285c12ee52a8aa11c7ffc1eae08d707878223c145e6042a411d6d0c10f20801078487ffcf3860b610770827841e921fe7050b8315c11ae43c3054a83a54e94a0be736e1838c2878774a505f39800c1c616dc386dd87eec18760b3b073383c9cbc4179c38fff9c30cc3860f0f0447828bca08561c387849130c1e620d4904bb8303c1bea7ac33361c35a48d8774a5061b5eb0e3fe60f45326183314158a7e2d077b833dc186e6ead12e489dfcc5da0f76aa61d66b48f5964c3aa668fbda898758c326125e30e1e9a5ca4ac61c37dc159e0d5f29fe5c30e3ffe0f01044085f9c1b2e0f572354835a4db06574387a282b34f305474385669b2a4db055b438fff85ee4132a0d95064a9350c16c217e706cb9eaa41ead4d43840083c243ffe74430798825241a92097706078223c17020a4907a28fbdcc00634d9069d826ec164e0edd3a52830dc1cf2097907bb82ddc1bea17c304c89617414620c830426833d2e8871fff25c19a10c142e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x246532d58219c1876083b20ad831dca5b61fb51d939d98aa5b70b8304bf58b6e10020f090fff92d6c1e820db105d883524111e0e8f32d582e0c121e415b061b828b41ad20f4512e497d6ed6b60ef73266834ec1d0e0c673d448e6546daa4708b5addbab4af254b5b8fff9d56c15fe08bf32d59f56e17061fff043f83d1499c5755b84009016c168266d33cadc2e0c1e8a705ab4adc7ffc16ae0b0f06bf833fc80b5415b8fff9596c14ae0a0f045f85efca935565ba32d82ffca949465baa2d9e7acb4b70ddd046987ffc14860e4304a183b5c1d1e0bdf0fee828f494360afeaa2dc7ffcc0b60f45382d9d46c15fe4ce3043f5c16e1dae4ce304ab5816e1d1e54a4a02dd6e6c1aae0d0f0417834fc167e0b7f047f996ac17066092adcdc3774e3360f69047482ba4102e0a7706e7824bc115e67250be783d14c1e650f3056283d3c1a9e38ab052c5c66e1bba08d32a4d822f417a60dd706c7830fc177e429b073f983e41e8a0ccd04f687fb4e2520d692edc821da85371fb50ff983074ecc6612d27359b60aa9370b093a8d822041ec208e106cb8215c19ae65ab05c18395cb6361ff3060e8972411360c0b04c585f44fca60de6ad8dc2d3418c61ff3060e9208c4b92089b06058262c9cd60bd136c15d46e1bba08d33bf583cf414860e4304a18323c17be0ebf0fee828f4fc374a1b063f87fcc183a766307a2939ac2f6e0bcd3cd682c4c9b594a1b8ff99bfac1ba20d69066682e0c1e8a0e6330888216c18b60a5b06768302c1c160d0b0405832ac14560d5905ac93aa498b26db4b7f5c5edc1d9a5078bbf5d2fac1bee0d5f05af996ac170670f3046f52faeb3d61fb522f59e7ac1bba0855062a828041a02083d049e82e0cf8d545eb85409e7ae170665aaacf5d7bac150265ab07a28972411360c0b052593852bdd74eeb0fca9b54a9dd7556b3375838fcfda566eba7b98377410aa0c55052a8395414020d01041e824f43fe60c1d3ab582b3489d60a9507a2983ca89d736e70522923ac179a33b6a475c2c243ffe0af305f287f945012086316cc8336c13b6083106188302c11160a11052582fac1a360acb04248de6c3fea08a9058e82cb41011756bbf2982adaaad70ddd32d58215418aa0a55072a83404127a0e3f0ff983074ecc6766b055b939ae1ad27a90bb35c2b34c4d608152db9983cc1ede0a9506fa82f34ce1a4008b135c3d14552e60f2be35c38fc88d60ab707a29e22c50126175066d511ae1ba20ecd0584829d411d60ceb0575827ac41ca0c0b07058342c11160b4b0be582e6c19b60bcb05c58296c125628090418830c416c639893c618866c14220dc31a239a6e2cb574a2b35159c6ac1e6217e704bb91b0ae3570ddd0fff94aac1ed208e905748205c14ee0acf06e7820bc145e0d2f065799c942f9e5773051b54aae17ba1fff3c5582ef415ae0a8f077f87edc89566ca5053f512ae3f6a7f72bc55c7ffce1560f57078792e32e157472b06ab8343c167e0cff06db99cac19da75d30fda9eccace576ca529fe51cae1612592b0458832c41b120df7040782e3c12020a89041b994ac19da0c1d27698383aca57792b2ba18383af2570ecd3d0a564aecc56762b3f1587ed4825650ed063b504ae13da75d2bf15c2f74d66617bd3fb9831daec5740b905668379acc570ced2d1582f5c9ba55a2bb2909a32ad4570dd13e15528ae10020f0904a082324142e57d2be15c20043ffe774b04798205450120cdb076d8302c1a16082b04758242c153659cb07a083cc42fce097704478263c109e0d6925e5833b4183a6111259952f2ef396090f1c1a980a457920d5905ac833dc6cfa0ef707bb964741cf257e2bce5c33348bd959cba4e599c94967149cb8fff9eb2c1dfe0dff07ab83c3c145e08bf06bf821fc8d960ced265951b2ec51a4ce2bd65c35a454364ccb06cb8215c1aae0ad705eb8a3441cae0c1d37395332e17ba78cb05de82a3cd7c60a7ebc65d432c919668cb8bf692cca91976de30bdf9accaa1970df704078343c171e0e0f060e828b4f8f1774bada583cc41a1e0a8f07a29e22ab6970801078487ffca8960f4104d885ec41a920b490bf3825dc111e098f0427835a4d7160b090487828b4183a664b052283314158a0ef7067b8cabcc4124aa52ba95992e3fe634d93a258b8d417ba64cd069d8289c18ce7a891cca9f2e466ba40cd0fde5d12ea99a0ea6aa25c334c3ffe704b071983bfc1e8a1fcd2ec55c12e9f160d57041782cfc19fe6b8b3d9987efa9f17578b07a29762aaf170b4d205c94e2cdee64b8b35c5c27b4ca414b8bb4528d2cce6a5538b8fff828bcce4a0a2d0be75762ecb16598b053b82b3c1a5e770ab2c5c2c041b2e0ad73b855662ea316080f05af826fcee15518ba0f99fa2c151e7ef2bf45c2f7419a61fff3c45975cc1a860b4307a18230c12660eff06b487fcc13da0a7f07849eacc764e083b049d830ec1a76092706bd96882f11752f33f799422c16d20c172fb95422e3ffe770b06cb82b3c1abe0edf051f9542aee171fff2185837fc1eae0a2f079f822fcd11a5d730fda833b4eee5430b86b49942c3f2a085706e785efcaa1765f32eb95942e17ba0cd326058278c1bc60be305eb832bc1b7e5d730ff9833b4e64a560b04f6825faac173b27041d830ec104e086712328254c198a0ac505ba8297c193e32af31049644a9817480b078082204bae61ff306769f1e4af820e56a405c37749be60855062a87fcc3fda4ff33e3c838fa9fe70ccd04f6821d411d60eeb10728302c16160b4b06a590fcc6f364774a1f9c25e4455217af059199be29be745f322529d74ccbe709ed30f9517ce1bba1fb530f983da411d20ae91955983cac3e76b3320f9c33b4bae57ef38fff8320415020e7706fb8203c1e1e0b8f2eb9835a43fe60ced3e3c9f962a5e71fff05a6902e4d9e61fcd07875b3ce3f9a1fff051783cfce906688ca279c7ffc158a0cc5068f925142f3d70f386af9024aa1e70cc53079c7ed4183a4ce2bfb9c2b34bda55f7385e79a472dee734b33af153dce2fda52fcbbb9d463499c5) (ReplayFast.packedGroup 5 0xa790bc8835ba930f790706769061c182e5106a0c3c7ffc8d0e0c57046b83b5c2fae0c1d2f3d8255a8d0f1fff21438223c1d1e0f8f060e8243c17066520a143d39ec3ffe5487045f826fc2f7e6c06aa43c7ffcba0e688707b19b01c13fd68878fff9fc1c15fe0f3f2f3d8207410fd7f07bd039701c96f663072f3d8377411a60a4307218250c17fe1fdd051e821e4fc356307843c9016c183a097eae83c7ffc18860abf0bff83bfcbcf60c1d053f5e41e940e7107055f85ffce00d7107a0839441e179e0aaf2b3d5041edc0e0c0f07c79c01adc0f1fff3303827fc1e7e7006b303d681c2fae4c06bd03c36fcd80d5a07b60383d8c980d4a078fff82d842fce0c1707ab82b5cb80f0bd73603c21e480b54c078fff9c01c18ae0c0f05e7834fc1e7e0abf06df933eae00f667b052283a54acf671fb074782c2410f265ab07418972411360c9b054d8266c198a0ac506058382c1a16088b077b833dc1496082b04b5821ac11960edb0785991145012403cb8fdc3c24f5f608c9076b8275ccda60879066282b141d2e0c97375689722f5f778fb397d8310c99061fb6b97ddd3ecf9f6695b063c836daf9f74cfb05ff9320c18ed4cfb843c9d46ae9f71fff057f82edc18f250fabc7dc7ffc9cf660fb057f821e4a1f744f332d5583ee8ef60c43043c996ac4b920cc505628217cdd5a0f1ea3bdd2decd6f617bf373d5adeee6f6697aa5bdc28fcdcf5737b85ee8334c3f6a76631d93820ec18760867373d8278c1bc60bff35ac821e4cb55697bb0bd831fc12fe08792f75585eebcf60bff043c9696abcf708793cf55b9ee10f25b9aa73dc3dfc10f2695aab3dc21e480f5667b843c8377411a61fff203d9d1ec98f60c4305218390c12860ed7074797aea98f7547b32d55d1ee1efe695aaa3dc7ffcf0f6487b04475e1ee3ffe707b077f921ee3fe67fbab83dc7ffcff761ff3315d501ee165e691cbfddc20041e121fff309d82d348b760f4106d882ec41a920b49044783a3c131e084f32d582e0c121e0f4512e4996ec159a0c36b2ddc35a4beb545bb86ee8234c3ffe70bb34ad91aec14860e4304a183b5cbd770bdf075f82ffc3fba0a3d3f0d82bfa8d77080132d59caec16821fd73cad5caee3ffe7cbb315dc37fc117e7d5abe5dc2f7480b617bd12328219c1876083b0666825fcdec63b270566831dae1770bdd066987ffc1b7a0bbd062182d0c1e860e3304998275c1d7a0833077f996ac19060b830784829fc1d060f4512e48226c1d36099b060582c2c11160bab06d583c2c159a1fb706b493f6ac2770bdd066987ffce3b60dbd05de8310c16860f430719824cc13ae098f075e820cc1dfe65ab06419b0ec17060a7eb61dc3d141e120e8312e49529411360e9b04cd87edc18160b0b0445835a4145a0bab06d583c2c9fb752013ded834ec1af60b272d105ef6e1002093b06a387e9c18ce3b2707a982d4c15ea1fe3058985e4c106a0f1f070283304608a0d2107408c354835171db85ee9a56cc5b617bd0feb8213c17fe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6b8aa323c7ed410f21f93060e87fccecc60f452e238f604b61a0d7aae23d311cf52208b6a623d2e1ce252444705e69d132888f0cc5056282a7c103e6dd11957830ac1c560e0b058585eac1a967b87077887fc41d020a1906fc5ee1e10123c3905388c1d2970f25c9044d8302c131608ab04b58285418c6083132c382f3485596587a3ba96be46632) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1fe7073b83c3c151e0b8f360358d1e161208d30fff9261c1d8a09c506e282f14132e0b9705fb83b3c1cbe095f066f82b7c13be0ddf0fef820fc13120ed3232383d7ca5f2) (ReplayFast.packedGroup 0 0x1fff3ba382da4142e09770667828bc1a5e0caf36035dd1e16121fff31a383cc41712))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 124)) (b1 : f 1 = true) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 8, 25, 32, 41, 65, 77, 87, 90, 113, 152, 168, 193, 207, 213, 249] := by
    by_contra hno
    have : (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 38 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 8 ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 152 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h8, h25, h32, h41, h65, h77, h87, h90, h113, h152, h168, h193, h207, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b1 b4 b12 b16 b20 b32 b38 b43 b45 b56 b76 b84 b96 b103 b106 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x7d303d340e9a1b4c0b4d80d3075341a9a054c094dc02983c9a1ffd07fe03fec37f817fa03fd07260326f052601268713418983bfb02260426801343f181f1b81e306e34171a038c1d8d8363037f40bfa058c098df00c60f4683a340d18151b01460e46832340918111b8023027f403fa1f0c0f0d81c306c34161a030c1d0de0d0c050d0486804307bf61e0c0e0d03068283008370e060606810341018001b077e0ffa81fd437e817ebf01fa0efa837d40be813eb00fa0f7a81bf41de80deb86bd02bd405ea1afc1cf5833d013d411ea0afc00f5e0f741b75017e82dd00dd61d740d7502ba825d005d70f3a073a819d414e804eb0e3a0e7e833f418e808ebe087400750fda83ed01ed61bb40bb501da876d036d702da04da806d43d681d6b035a055a80ad43968196bc0968116a00b50f9a079ac0e6809fa08fd0d9a059ae03341d35069a814d004d61e340e35031a828d008d7f0e1a061a803f40868106b001a0fea83f540fa837ab82f500f543baa0dd41f7d81750275403aa1ed40ed5e06d41ad5056a80b5073560cd404d5046a803507d5707aa03aa86d5416a806ab0eaa06aa8155412a802abe0f7c077d0f2a8395019560a5402550e2a811502157002a0fca83e540f28372b05ca01ca876541b280b2bc1328032a1e95074a034ac1528052a1b7d0e4a064ae0b7c0495044a802507c560f1407150d8a82c500c57e1d14037d068a8145075f609140d7d02be825f005f70f3e073e878541c280c2b050a010a870541828082bc1028002a1fe507f203f2c37c817ca03e50ef206f2e05e409e500f287b903b9606e41ae5057280b907397c19c809ca08e500720fb2c1ec80eca067d0db205b2e03640a7d0eb2835901596027c09650e3e831f011f78059021f43cca0e64066582990099438ca0c64007dc08c810ca00650fde07dec0f78377a1fa40fa5fe0bbc03bd03d2876f06e960ba403a50ed283690169704d200d2836f40b78137b0f52075281a941548054bc3948037a0ca502520f5ec1d78114a00a50f920792e07241b25059280c907496052409250092878901af7c1c480c4a0a25055e0112c0578397a0cbd06120212e082400250fe283f101f160bc403c5025e822f002f78771037140b8a09c401c587b107cf41d8a06c404c5c1e780e7a1b3d059e019ec01880e8a1d3d0da205a2fc06883a8a0d45069e029ec0a88128a0145049e0f22e0e440645009e8091071160c4404450422801107e1783e1078f40f0a1b840b8580e1076141b0a05840985c03083d0a0e8503420542c0508390a0e3d02420042f87c103c140c7a07041b0582c100c14147a1d040d05c0a08120a01050f020702c0c08140a023d0e1e061ef01020e02830140808100b00020ffc83fe40ff037f382fe00fe43bf20df805f9827e007e43df20ef806f9fc087815f202f90e7c041ec19f009f2003d047c007ce1f780f790fee83f701de607dc1b7901bc86f7075e782f7035e40af209780179879e039e40cf203dc1dddc14f01bba027902ee0e3cc18f008f20879003c04eef87ee03ee40f721bb80bb980ee007743b7205b81eddc137003721eb9075c035cc15701dba02b9036e0e5cf025c045c86b7415b805bb005c0f9c83ce40e70367382ce00ce439ba0cdc1d3981370237401ba1f5c0f5df834e014e4127201381e39838e018e4147202381c39c187008720839001c0fecc1fb00eba1b5d0dec05ecf05ae0eec837640bb013b300ec0f6c83b640db035b382b600b6439b20cd8035d81360757411b20d5c1f59f03ac05ac80d643ab01ab302ac04ac805643cb01cb381960157414b202581c5982570316408b208580059e1f9807990dcc805702e6603981d9906cc81660797704cc00cc839743d301d33034c054c819700a67fc393019320a5d024c044cc01303e320f19012e0e2ee07181b19062e811700c661d18085d068c8017014678246004643f3a0f9c1e1981e706e74173a039c0e19c3b380c320a19010c0e0cc183008320819000c0ff4f83fa036740fd21be80be980fa077a41bd205e809e9c03d03dd206e90d740574c05d039d20ce902ce0274f04740fb48267403383d3b07b403b486da416d006d3875a03a740d3a0a9c0169879a039a40cd20a680269f871a031a4053a1c9c0469821a001a43f520fa807a9c3750193a049d05d40ed4c0b50113a009d0f8e00d4f078e038e87aa41d500d5305540654812a43638115382c707ca41e5207281b2982ca00c7406521d280d29f02940e8e824a402501a3b0f14028e828a438501853810a020a400521fc8091d83f2004743c3a07c81bc9e0bc803c9070e837201726061c0a1d04e4807207b270764010e83d243838369305a401a4875241a90183bf81520252402921e48041d82070292404921c480c49c0890109200490fc407c4c0f1037120b8901c40ec4f000e0ff6836240b10131300c40f4483a240d101fdb82a201fb437da0bec03ed8222002243e120f081b09f05840184874241a100a1304840084878241c100c138282077b404120dec1c09817b03024081208080009e0ff007f10df882fc00fc61df00df102f8827c007c70f78077881bc435e015e301780e78833c409e011e3f007804f687dc41ee00ee300f60f7686dc416e01ddb80dc075c41ae205700971805c079c41ce206700a71e02701c710638811c021c600701fb1037686bb01ec705760dd882ec407603b6306d80176816c4136039dbe01b01eb1075881ac02ac602b01cb10658812c033b70458005887cc409d81e630398047686cc4166001dbc3ed81eda03310e980698c0a600eda093100980f18e0e3006310db6828c008c61c300b6d06180218ff0418001887f4406d81fa303e80de882f4407a03ba38374075b41ada056c05d1825b0274403a21ed0016de0ed01e6d073681b402b46066c02d10e68829b009b7066802688234401a038db06360236821b400d83ea3e0f501fad07d681d401eb61b500b5101a886eb0754706a802a88254402a03ca3072803288294404a0175bc38a0075a0c5102280428c00a03f220f9103c80ed6e0dac05ad04d6806b06e461eac0b9101c8876403647e0590099100c887a403a4606900a9101488724032470248044883ab401203e230788038886c4416200623c3a200d5a0d1105560288c0558395a0cad04880708e04ac08ad03088284008461c100c110056810400047c3e583fc21be1079605f0c07c03bc20de102f004f0e01e01ee1077086b801cb61b2c0b2d017087380338781380238401c21f600f6180cb01d8436c20b600361c3ac01ac2056104b000b0c3cc01cc21d2d03300530fe02601c61063081180218600601fa10696814b024b707d0009681e843740174301d00f16876841b400b43c134003421ea107500350c154005421ca106500250e08a000a10f9083c8038b6062c0a2d011681c806c87c164006421d2106900290c124002421e2107100310e0a2002210e108308070b60c2c0821001087f003f0781f002f04085a082c002d87f300f043b8205c009c1c03801f9a07cd0de60160c1980098208c100600fa0fc1e800e821b4105a001a0c3a80179a03cd06a002a0e094001410f208390019060a4002410e20831007737837301104108200401f8183e001e04370205cc09cdc039817021ecd01c00ec0c1d981b020581036604c0f806007a041d0206800a8180a007204190204800acdc110001021f0107800380c059836020b0101800e80f0680028082404399802030f00070081804140004038333070041802040004cd82330200401980003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85505c0821cc2d0a097105894b4a63c2a0ca31094494a63dba2db105e94a4a62c261e1305b8484a63dba09790fd5821ac15161e8b04ad82b6c133609630fa982df4117924298f6e82f4c16fa081317e482cca7f930a9105644bf263c2a0ca304b1825e412b633c9854587eaa47930aa3056685d8a5b9316970f5b821dc14ee1777047b82adc176e3d091a24891c47e913ac98f6e82f4c2f96082b061582a2c1b161f8b04ad82b6c1b360c3b11d84fd2611121edd0b8487c245c920adb0b6d87b6c15161e8b06c585f2c3d360bdb0b1d82bac521208bc9724c7b7417a617530fa98d42415161e9b05ed89424117934498f6e837743e4620090b8487c245c1208890f6e8a62415161eeb05f582b6c4e121753062482c0c3de2210894c4c22242d561fab1d0485b6c3db609db0f458362c171609eb057582d6c103609631384831242c2a0b29042a825e46e130839056c49c2618e2167105c0822d417420bf49e84ce7c43e462a089a84c37c451e1250984098364c1665290995788c4261be20c489084c2e043f820bf49704c322c15160adb1d04c2e4c2ea52a0985e985b2c13960bcb05458362c3f160bdb05ad8376c47e1200985e985f2c18560a8b0fc58256c15b60c3b11f8c258c7be317530fa98264c4be317b305994e7c63dba16cb16e887b74179629b10fc582df41bb61f529578c222417a609c906e4821543c2a0b3304098fc4251e31edd0b65823ac3dd60beb056d85d4c3ea6257106c58366c117a08fd0b3682fd24ae3088905e9820ac3fb60c490f848272418e21671042a82e043c2a0ba1059982fd4102608b49238c7b7417a60c8b04c585e2c15160d8b0fc58256c15b61fdb0bcd88ec63ea608bd16d8c2df4102625b184b18e6c619460b3294d8c7b7417a616cb04e582f2c15160d8b0fc587a6c17b60b5b06ed822f412c61f5306518204c166530b186c58366a416309cb06c582baa5e6309dd1c9087a8c43a13b3184ee87ff44a6133318f6685c243fea2d3186e58d4c61716081a9298c200c3ee5393184008368c119a0c0b05b0823b415e936318fc58232a4c63098b04558a8c667820b809918c59c4189122318f668fb4459a21ff49a18c31641449243186c587b6a70631ecd10184a0c6128620309818c2cb43d5920319ca08c304498237d186a58232c15161f8b0f4d82f6c3eb63fc096e8c22f46ba30a8b0f4d4974612c639d195c887b6a53a33ed1176887c2243a30b8306054fb463d9a08309768cd344139536d1926885caa4da30bed0ba988b4411b132d185c5832aa45a30cab05c58276a59a31feb1a68c362c2e9524d18545825aa71a317d30bd18948261a31e230fb9483461b163f51845587d625ea31e7b1788832ec153a2b51863385b7266a316dd054e8fa427aa309dd05418320c18152551863087cc272a317d3067d827ec1a7616bb0f6385e9c122e0dd50b6e82b74153a2de09e28c322410d235e106ea82a742f8e16dd0b5d8299a7f230b5b06c587faa6f2308d90fb18ee4611562b9186c582d6a672317a711c8ca20415913d918564833ec13f60d3b0b5d85e9c122e0add1f48c59741b652e91864485f4c2df60dc704338585c5ec20ac9056e821a412ba0dd51448c5dcc1b653091845d882461b8e0dd49f88c5f0c2ce52f11864485f4c18f61e7b069d832ec19f60c17063382b241b66095d056e4a4462fea31118fac8306c3f160aaa9708c200413ba0c350b1a858fc2d3a16dd1f9082a32582316210b604d046191217d31b7085b7415ba0a9d1af082b2419f609fb069d85aec3d8e091706ea8b78610160db29af0c32242fa6095d0434836cc1baa0c17069d87b1a6dc32ae1064449b86117608669d70c25741b652ae18bd38319c14ce0d3b065d85aec19f61e7b0be382b242e6217a906ea4bd8610ce161713b0cb0042db93b6184ee8259c3fce1e7d1eb0c7b4c15060dd29ab0c23e4150e3961869d8261a52c3088b1a304c5861912167b0b7d8a8042e6136618f228251c168e0d3b045d87c1c3d0e09d9065c4d186100209dd0b6e85e9c3f4e0867069d85cec1176166704d387f9c1ba61ed30541879f4186a1e350f564e6861a76080706344c6863dba2aa11350837d415fa08d89350c29b418da0df29550c7b74117a1f0306fa85bb4116934a18444827841bc217d09450c2f4c45023ac10fb14fc8647820d269790c2f4c16660bdb05458316c1845332186cd8362c3fb53d218689859ca5a430c171a90c34ec2f4d25218f398248a7243165d0f518233262430bdb1090c2a2c7c43172b0fac4b8863dba0bd306458b08461812a218f6e82f4c2f9639411610c2a2c11860cc310804e08613ba1efd0bfe8374a40431e150b3c4ff0645022dc097e0cd004111137c18be0823624f830a810b9b8b702578317d9056c4cf062d321f5891e0c5cec3f4d3dc1849d85b025b831edd05e98870419862ac1154082cca43831edd05e98358c2ec608c31d60c782c16652ac18f6e82f4c198638409e60c7b7411d20ce9053c493065a820b810428820c261831edd05e98322c1316178b05458362c3f16095b0fed85e6c44812d4184448c6044a83298106244e5063dba0bd30be5820ac18560a8b06c587e2c12b60d9b061d8890645020b330f058aa042ec638418f91822f2508308890fff8237c18913f818f2e82b225f030c3106e0823624f03085d056e4ee0615ba16dd19c0c79742d3a0ac89ec0c32242cd2096905644960611122e8105e94a60614a2083098c0c584418612181960082b727d030c930f3e4ba0612660c489b40c222417a61f8905994aa063c1617c30fb148a062c160ca30bb14b2063e3a0bcd0b6e492063d160d5a9c40c2b642cf12881869d833ea610308bd05c085e6c3f16178a9b80c30a42db927018b0b8b0045603167b0b7d8219c7a0308b10f988322415ba16dd0fd4858a41591210184ad8358a7c030b650492821526c0309f9053c498062df61f311500c2b4415913201856485d442d813c0186fc824e2580330010be94d00617020c4904c58362c10553001858587c2c1b65) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1edd1c8287b7419160b811ada85d4c3ea60b7d067e8b6d416121ecb0f458212c2c960bab0610834e4162133b5853c859e415460d5096dac59b463b135b584ed8376c17161f8b06558206c17960bf51e82858644da13ab58444891c473e23f4906f082f8414021689169487c244e6a0a8b066582b6c52521f52939ac2f4c17b62429059987d4c2f8616db0f4582b2c1936163b0b96884d63ffe0b710b8e82d942ce5263585e98328c558233210599488d63dba0bd30fff8d6543ed208e9067487e5c3dee1ecf04e785f3c3c5e0d2f0b9785abc12021f0106b48bd5461aa1f530f8485b2c3d9609cb054587a2c1b161e4b0fd582f6c13d60b5b045a88f24182639b11e2c4a3561516095a986ac376c3f160bcb0f844bd5611120871121282a2c3c9617cb0fd582f6c64aa16db06ed87a2c3f1609eb05e5822d42e12167106248585416523cc0992ac2f4c2ea61f530ff1822b4116a09eb0f8e87a2c3d960d5b0b8488f241b260df10599835442f660873116c829e26b2b0bd314ca834cc59d129958f6e88c543f82242505458322c3f561e9b05c08ab04117a1799138a8dc647bca27190fa98258c115a0d5b045a87a2c13d52715844482f4c174a1fa50b3c48c5611120bd3180a83694174a17a50fd287a2417120c331fdc89fe4151616cb05f58256c15b60b0911e485d4c64f208630b3685fd2602b25a90f9188f927fcb08890f4082ac42d621f890bc78293c693123e5950487c227bcb0adb0f6d82a2c1b1617cb138c82d6c403209629f72c7b743d9a22c50bea8ac945aca16570ba7827bc17de0b6f05fb896a443323c9915b282e04510a16a10bfa8b3447da12b658fe082f043e122ed106184b596111232651fd28378417c208490f1b85cdc694235250ba587c8c486237989932c300410a23ed114e882d2c2e961e8b06c5827ac3db628249fd2c7b7417a62ca50ba987d4c15c632a50f8485b2c13960a8b06c587a6c17b60b5b0bb187d8c45020cc3156085ecc3d9e0b329952c222415621fc116124b29611121edb06ed8362c3f16174b05e5830c42e121f0905e085ac458492b258f6e823f42efa1f531ce887d8a6a4b088905408378417c208490f1b8d2845a520d4b046582a2c3f161e9b05ed87d6c4f812c25901282a2c484b1eeb056d8a096116a08ad0fa94809611120c8b0be582e043d9e31c50fa9822b4116a09eb0f4582d2c53020c310f6483122638b08890b6d87b6c3d160d8b04f585d2c116a2981191848b1611120bd31998888c43fea0b2906f082fac2fd61feb040d82a2c3d160d8b05c587dac2c96174b057582d6c1b9609db061885d8c3ec61f090ba987b2419e609c10b88878e410aa0ba50462831e41a2924458ba98220c15b60a8b042d4811610022f61045d87cec2d820c910458831ec3cf60d3b065d8305c18ce27609cc2c372c17160cab046c486163e6208b105688ff226d0b2f610fd68ea1611760da69542c23442d813285845d88a163e7616c09e42c2a2c2e552c858bf885c22690b1619046c492161672388584e087c22510b1edd06ba82e84117a17090f4d82a2c2d953b058f6585fac2db63da90b844f4162cda37c105844d4163e5608d89282c5cac11b13905854585cac15b61f53067e823625c0b0c01110287eac15160beb04ba82fd2440b3a7905fa85fac10361e8b05c582b2c1b9609db0fa98784c2c2622f893fcc7b7479f208fd069a82bf42e6a1f53056d85b6c1bb60a8b0f4587e2c19161fab0565879ac17960b8104c288be616e229789e7cc7b747f720a8b0b65859ac3dd608db056d89ba43ea608bd04cd85e6c3d161f8b043585e2c7cf20b81045a822b452f30b090b508368414f13e798fe082084166a1e8505894e9e6134217a1053c4c9e63dba0b93045e884a413361e8b04a5821ac1aa220798f50859e27f731edd0f2587eac3d3608bd1560825e42cf217990b81835442ea639d111e44a6e63c2a0ca304b185d6c5d730b8b0b75821524d731f53056c82b6c151616aa915cc34ec18f53cb98be9833ec13f60d3b0b5d8345c122e2c0106d982a743ee5373985e9824ac2fb60b330fb282d9412313d3985e985f2c18560a8b0fc58256c15b60c3b04b187d4c6c730ca3043982cca747309f106244a8e610020c8913ec834ec18f608b10f988324415a208d105648ff662d8216fb1becc22ec3e7527d99b6c8322277b30bf50ff58306c1b161f8b05ad82aac4bb309631cecc7ee43eb129d996008375263b30bf510ecc306c3f160aab046c4db6619f6080705648797415a20c68916cc22242c2a0c490b64821b42cda2359069c8353c180a169118b0822ec76b30aa706d382cb42f59235985d585eac3d160d8b0bf5837ac116a0bf498acc592c14560bab0be4834e41a2126598444858543d2a0c4906e4859ca78b308890f3c859e411520d509c2cc7c8c6f320adb054587eac3d321e789bccc7b7417a617530fa985c0c13261e790fd5821ac15161e8b137485f6c4be1219985e98322c13160a8b06c582b6c4dd21fdb1ef848a6615160c8a9e4cc7b74147a24989a4ccf424161124998f6e8dc641c06175306ed87e2c179617089b8cca8242e11271985e98322c2f960bdb0f1d8806454121f091ef88222417a616db0f6d8276c3d160d8b05c5827ac15d6081b1384831242e521f29042a829cc1666099306f94806611121edd04818380c2ea616db04ed8376c3d160b8b0fc5827ac10360bcb05fa87c243f8227091774c2e043de20c489374c7b7412b60adb04b18380c2ea53ce9854582f6a59d308890f6e82f4c11860cc30561878dc2f1e0bdd04f78258c12b60d5b05ad82a2c3d160d8b064585f2c3f5609eb04e587fac2e121f091384831242e522a698594825e264d30b8106f8831c418912c6985e988ea415160bdb059985c2413960bcb06c587e2c16b60ddb04b1833cc2ea523a98b6585c227b530bf50b3685d4a6b53353104ed496a611121edd05e9822f43d360d9b0bcd82a2c1b161f8b0b65823ac3dd60beb046d82b6c1056178b0fa985c243e122709062485ca43de2) (ReplayFast.packedGroup 6 0x81d15ee4fc4e11120bd30f4a8272411ca1f0918f185b2a46270889150987d4c15b60ddb054587e2c2f961fab05e5831242e1216150594829e25427088905e987f8c67c61f090b658272c15160d8b0be587eac17b60aeb0624858542cf23639042a4cf8e17a6087113518ee8c3cca1e950b428db8c63c70a8b0fd582f6c736216789b71c222417a60d4b0b6582dac12b6170906728ed8c166617db061d87a2c3f16086b0615829e416520c489db1c2224191217d304798328c12c6167905e1878e410d60a2f0f458f2e43f963d810624834a416520ac905e885a743d6e0a910494837ec3ff60d3b0b5d8305c3e2e2c0113d1c7dcc1b653ba385e98e68c16661e150651821542cf233c904754e68e11120bdb061d82a2c3f1608eb061588c0a4d470bd30609821cc14263f0305b84f28e11121edd05e98f1745c46168106f082f843c6e1689045e8f4245a521e9b06cd87c2415160d8b066582b6c3fb61f5305998304c7c470a1305b84b88e11121edd1f6187f5459860bf505f585fac3fd6081b054587a2c1b160b8b0be58336c15d60dcb04ed85c243e121f5318848222417a61671053882724162608550bd98ef627d871edd05e982e041916247105458230c1986095b04b14b30e11120bd30fff82f543dae170f0b2f878fc1a7e173f0f9f82afc107e3d7d1fbe87f8c5d062783191e82a2c17b60b330f0a8a10c10aa09c906b285d943e121ecb06e587a2c1716092b06558e10e123208d89421c33ac15d61e8b06c58336c13963c3c93c1c2f4c2f6608e5040e89f743e1209cb06e58362c17160aeb05ad832ac4bb208549741c222417a62d030609821cc14263f0305b887c242d9609cb05458362c2f960aeb11814fc0e11120ccb056582a2c3d1617cb067588c0e18921615042a4b40e11120bd31d0182ccc17b60c3b054587e2c2d960c2b1301cc4242e113a038f0a8328c68060a8b056d8364c2ea53403844485f2c2d561fab06248d7f453720963163482d6c16520d8b04bc822ac15b20bd9046c4d7f611122afd042a82bac1b1609cb045585c241652097915e08236255fb08890fff8dc2412f20b290528825442e1209cb06c582c6c13993f7d8fa98c35410e2081d0436828fc196a1f1d15364f5f617a6247d0fa982b6c3db609db05458362c17160bdb057582d6c19561f630bb188a0416660a731a3ece76410a9247d844482f4c3fc6243d199e8d6f4151616cb04ad85c2445020b33061d87e2c185631089adec222417a617cb0fd582f6c18920b330b0a8328c45020d5b05ad85d6c3d160d8b05c585dac139608ab0b7585c243e120855059485a1412f208d905ec83392667b088905e98c8f415160bdb05998785445020b5b0bad8362c171609cb0b7587c2413920854991ec5b2c11b63c3d8f84859c414e20b12921ec2f4c2f661f63040e82d6c1b1609cb0f8489f76147e087115eec32d43e3a37ac91eec2f4c45ba31dd0fb188a042f66296d1cae4c77611120b5b0fad8362c3f1609cb046587c243d920c30916ec22247eba228104ad87d6c15161f8b0be58232c4a813f5d844482f4c72ba0a8b0be582f6c18920b330b0a8a60410e62eb90fa54e57617a60d4b04758256c10620c310fb185d8c18f217b3042a878e45e413c5d8fff833347d3a3f9d182e881741a7d305d971082e0240bb1fcd041f4fe763dba0bd30ffa8a43417d61feb040d8230c15160d8b05c582f6c16b609db1140897c43ea53e9d8fff85a04146e3525061685a5a553b1edd06ee82f742fba1fdd041e8ff9473e224710b8487c246fda17f1044482e047b9a316d06f082f842d120dd116948d8743c261613121482dc417b60a8b06654d87617a61fff0fa982b6c3db60a8b06c587a6c17b60b1b05ad8b704166617c31ff6c258c154609cc9bf6c22243dba0bd30fff823f42efa2b250fa982b6c2db61edb054587a2c1b160bdb05658326c2c76174b057582c6c16b62af104b182a8c19460b331db682e0413c20de105e8827341a6a21349db6c2c043de22b0c99b6c24ec3e760d3b045d85e9c2c2e21809cb6c2b646c01296d9e7482cca62db262d19d6485b619f616fb069d822ec3d4e0aa718184a9b648da3d8117b0822ec154e0da717d6491b619f616fb069d822ec3d4e0aa717d6c2cb4135937ad8fd68da143d4e2bad94408f602675b21ad043b8e7c448e217090f8482e0418e20df11586486b611120bd3185683694174a0855047582bac15160d8b06458272c11560b811be087c22615b08891cf8891c42e121f0905c08270418e22b0d059482f441a96174b046582a2c1b161f8b05ed87b6c3eb625290fa9498b6111209e106f082f841092169705e88352c2e960a8b06c582f6c3db624290fa94bf366c621f5a9be6c7ffc185a082d05df4af363ffe0dd70496828da7b9b08891c068fb94539a08491d5a4a7364a1a230d136682e042d161e8b1d8249b363d8209c10be0879c418e209711c664b3363dba0b7d0fe189ae2719b088905e987ffc561a09a506d282e943f4a0cd704878373c14be1f5f046f85b7c2c66087705af8207c185a0d6919fa87c747e1a324d1526c2a2c4a09324d8f6e87ffc3c961fab0b8d8226c15360d51069687e7412f20d2311c682df410c61f531ad487fd2471b1e6d0400821d46a0a1e8b05d585ce42f5e0c050b4882b94401a16c1046885cc418f60a7b069d85cec3e0e17270b43827642e9a170d0b5c4fc3610aa0aeb06c587b6c5b6a17529586c222475920c489186c2224171224711cf88fd224a1b210d150682e02521b1ff51fc887d8a421b0c8b054585b2c17d60adb1ed482c22541b1edd1ada85d4c3ea60cfd16da89036730a0b089c06c2b3447923f910ffa4803612761f3b069d822ec1bf6316104788d9d267eb088905e987ffc756a09a506d282e943f4a1f57066b8243c14be1f5f046f85b7c17be1e8906b48b8144cea0871107a87b6c51eb0d8b187ac2bac10a920f5864487d4c3fc61e13040f87c746d0a17ed1dac822ec2df617fb04338585c58020cdd0f2e82b24152236758b72824a24ceb))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c879018823ba590f2e07052983274610d38878f8c87912510f383b0fb14c21e13ba2f610b6e822ec2f4e08fb06638259c3fce0d3b0f698274c112e0a930f3e87a0c7aa20a25062e830225c0f17d318fd8bfec5ec216dd1b7d822ec2f4e1fa7054987f9c1a76173b1c108305c162e27a297fdc27742fa61e9d06d98305c2c2e0d3b045d8251c17ce09670f3e82a4c78f531fb84ee832f4193a36fa977dc22ec2c2d36fb8be98bd842dba08bb0bd38ed841a760893060b836ca49f708010be9884ec4d760c9d17b085b74117617a70f9d8ed841a7616c104498305c1b6617710f88824a417f6173b0fd38597419b9367b860e8bd824cf7161706d98219c4fd5327b86048289244f70a5306d94f1ee10020c8904ee85f4c3d3a0c290f2287c6417fa16c10b6987cec14a62bbb845d8585c1b6523bb9cdd834ec128e17a71b80886ea7377177b0fa38c6ee181217c490ddc200413ba16e906f4831124d77080104ee82a4c66760d3b049d8996c2d8217710f8c879141a8e17470b9d832ec2fce09bb06e9837f41941333b864482774128e17a705f385b741ba60c2905fe87912427709dd0fff859f4167e0cbf0f5f85af411163c3a911dc7a747d213c3b8b498307468c21f1d0b1f4e0ee17a6160b1d604c0ee17b61fdb05458362c2e5626310ff48236257b70c891ec885f4a47b7167118844f76e3e3a0c8c96edc7fd45a621f0892edc2e2c1b9539db86d587ce253b70a8b11d44c76e183a16dc90edc587465b53edb8b3a82e025db7261b0f3d4db6e2f460d2705738f96a55b70a9105464cb6e4e02160d1e6dc22ec144d2cdb84028ee6c3e6124db8f6382f1c2f8e0d3b065d85aec19f61e7b05338f40276b73351056e4ad6e2fa60dd304e9825cc5ab717f306d94d56e15160d8b05ed82d6c166608230fb14f96e12460c8c972dc5aec16cd365b94cd85b024cb708010644824ec19f6225b8b6087c4415912c5b840082cec1a8e16c10590834841889205b8be9824a419ba0be51f4849e6e3d3a0db29dcdc322419a20b15056485b941ba92d9b85af826fc12ee1ecd12604a66e1912093b0f9d834ec11760c7b130049a6e3dba0bd30fd587a6c117a2ac10561881e412f1249b8f6e82f4c11860cc304b14826e690a0b809f8dc362c11552f1b864487cec66da08bb0f2e85bec5ec20c9d05644b46e2eea1e7c9a8dc5b2c3e11251b840e826d42c19291b840082484423716c1049d834ec1b760ce0930dc32ec18cd3a1b8b4e8bd4254370801060b8585c1a7608bb063d87cec1162281b864885b0260371f1d18e94806e2dba2d2106d94bfae15ba0a5d056449fae2cba0adc9df5c2b241b6609fb0b5d8245a7bd70d3b060b4b7ae3dba21eb048087c04107a1e3d1285487ae3dba0bd31e358a5ac4ed6306b066182b0c17ba0c3d04b18992c12b60b5b05458362c139617090f84831c45315276b84448378417c21e37050082c04553a250b0f91897446f31296b844487b7417a608c318358378417c20a0105808aa7470b2250a9e35c7b742faa0d01044087f742c7a3ca29835cf4242e121f091855831c4553a264b0f918866417020da105d085a84488a099312558daac15161fab1955879e26d570bd3056d87d4c2f66323c9955c2f4c2d560bdb056c8d2ae10460b329255c258c16b60d8b13184c2ae17a62acb13158d8ac734629b905998ea2c102626a304e085f047b1616ab0f4d82b6455821f3904b18b8ae49020baa9b15cfe2c1111262b85e98b33440560a73041c8dc242d560a8b05b582b6c19ca16850fa9480ae11121edd05e98e68c71960a8b0be585aac3f561e9b0f1d8312415b208bd15608585416521f290411835e41666170306f94ab2e6096374b1cd18e32c1516298b0be18e92a71970bd3047582b6c10aa1f530f0a897c26e971edd05e9829cc74960a8b046d82b6c3ea6168505be82c4c4c6a09711325886646f32364b8b5082e024c97208b1f614e92e11121edd05e985f2c17b6298b062482ccc1bba0b2916944c12e11122f8b1fc5cf4e462112f8b85e98e68c53720b331d458204c53163d8b8545823ac4dd208550b0a8ac32531708890be587eac3d360c4915608585454d13a8b8fa982b6c2db61edb054587a2c1b1617cb0b1d82bac4cb208549045c7b7417a61f0104408d42c11860cc304b182d6c1b1609cb16424d42e7a122c849285c7b743ffe32b30bea824d460163ec30474833a43f2e1ef704e7878bc1a5e172f0f9785abc46263f131d794c02e11121edd05e982a041bc20be10f1b85a24117a3d09169487a6c1b361f0905458362c19960adb0fed87d4c166608ad1f114ebce11121edd05e987ffc7d861f690474833a43dee1e2f069785cbc2d5e231305448e64c3c2a3e7312b987d4c2f660b331e748c8f24ae716db186a87a2c2ce209eb045a4f9ce6f220bd306668becc61aa1f090fa985b2c3d960a8b0f4582f6c13d60b33060987ecc79a61f3497d9c222410e20dc919d987f8c436533b385e987d4c15b616db054587a2c17b6163b0b3982cca43670a2f0f8e8deb4103a082f0f66888d45b9132b3844487b743ffe3ca30bb487da411d20ce905cb87e5c3dee09cf0be7878bc1a5e172f0f9785abc46260a890b648fc4c73261fe50f0a82054159e2a4d044482f4c3c961fab05ed82ccc7da61f530b6d8c3543d16087106e4858ec2ce60a2f043687c747ba63f9d0417828b463a53dd386668218c63a6082f1c0687b3478b131d3840e832d454d93ed385e987f8c2f660a13046782a9459a622d39cc287c2279a71ecd18ac4b34e111208710f648bd4c12c63f531cc285c227ea716f112a94bd4e16b6375386c58964a4ea7094706a3834ec2e760cfb060b8271c7b0229d892a9c31e46ca63f9d0417820743f9a2bdd05174d94e10020ccd12c98362c2e9617ab05e8834e43d6e0d4f0517835a4180a0ae50f8e8a8e42d2227d910068d9841a761e21063d85b0411a2173092c9c22ac11b13993842a823ac15d60a8b06c58792c3f5609cb0f6d8ced43e121f5311ee8fb9410e21fe30666828bc105e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e37045e48c7e4a3e214f040a82a645d5d251f9f378807c3eb22eaf0b9587cac19561e95040a82a2c3d160b8b14a7898bc2d560bab06e587fa42db23885049c4807e3dba0a9906cc8a53c4c5e1fe9046c85cac3e560cab054587a2c171616ab0f4d82eac1b9616d9045e87f0c490926ef8be58312275df17d319b6888ec5ec122ef844482f4c174a17a5062f82b7c1bbe2ab71077c2a64685e2f6f8ff8833126edf1edd05e982b8c3dc60ac499b7c24ec3e76336d069d822ec17ce161715ad8bd8262df080106208bf3a7cdf344f1d374b9be631e09430447499be193a09289d37c9ebc529e254f13178f4bc785e1e95050a830547f5e080517d7879da7f5f0cef17d7c250c6f5f36af0fac49ebe3dba0bd3040a82a64635e0ae30f71821fc158a094314d7c848412d531af99878f0bc128617be9757c7fc45b9d36af844482f4c2e561f2b065582a2c3d160b8b064585f2c2d560bdb05d58372c17020c490b6c82ccc17e208230f0487b242e713d2f8f6e826641b320b81064585e2c15161f8b0b9585e6c426e2b0e9317cc8bc1b6e1ff905db4c8be100a0c0506d74f0be5c9e21371e874d0be12d60d6b054587a2c2e56099b109b87d625f9f0c1d17078a83a4f9f0bf104f882e045f8230f706454f73e53b60c8a96e7c7d64790a29ce92e7c2a2c739f1ff114e7c31ac12d60e0506624fb3e699e2c8e9767c2f4c1916098b05458362c11d6095b0fed8e0ec5d6d34cf844482a042d020de105f0878dc2e6e169705ab884dc100a099b0b2b87a2c153208150435829e24a9f08f7040282fba529f17770402827ba429f0a77040287dba5c9f099b05cd85e6c3d160b8b0fc5835ac14d6178b18874d13e11121edd0fb4823a419d20ae90f8087adc1ab208050b9585d3c151608150f2587eac12d60a7919da82ca41989318f844485ac43d620c0f055b8201417ee0a99040a87d646da20cc49647c22241bc20be10b4b82d5c100a1657054c820543eb236011d87ccf242e552b0f9d5b82362661f0a99040a8f43e3eb2172b05458322c18d6096b1887c2e041c0a0bf106624b83e193a089d15ed4983e170209990fac4a83e19122f610b6e822ec2f4e1fa70b23834ec2e760b05067d82fec58b60ac90bb8824a277ef0c891f5b82b2419f60afb0b7d827ec1a76173b045d85aec128e1ec70bd382f9c3ef60b0704638325c12ce091706ea88edc76ee31da9c7bc5b2c6ba23b36987bc2a2c2ce2351a9fbbc2a2c122239669bbbc2444189127778f6485c4276ef17d31b3b8277414a639770ff682d74181224769cbbc2b744cee09d298bbc5e84170121778f848f9de4bb60caa973bc794c68613677844e836ca4cef09dd0529831743da60c090549828943d061e7c923bc302c144a0d8305bc8796240ef09dd0b0e85b7415ba2b5b1ddbc350c16861e7c99dbc2a4c3cf923b78400827742fa616e90f74837a4148a1fc50449889ea7d6f0c1d158b4bade10aa09630fb28e6c2756f0819045e4aade1b9e087705b78201463ad2cb7864589a6c170124b784448ecdc4c0630b78be5820ac15160d8b0b958262c6a6d3b378b658372c15160b8b0645832ac6a6f1f59129bc7b743d3233c1189bc826c117921378f6e8310c450d2e37844487a6c1b360a8b06c585b2c105626029e1bc7e2c2f3608bc9a1bc2f4c3d360d9b05458362c12b61fdb11408d2ac514127d7846c8ef5e3fd20b8095ebc7b7417a608c3066182d8a5baf0971059a8b76a4baf17cb06e58980a53af1f7d045e4c75e1baa1ec705e3834ec1976265b0f3d822c255af0cab12ed85c2245af16cb1ae88d25a59af088918ab82a2c1a960ccb0b6582fac7da20c310ffa85fd413420bc105c08bf042f160b290fc5824242f362a9705b84c55e11121edd064585f2c3d360bdb06248e0ec4f2e174b04658c25c1b161f8b0ff587d6c3fea17f50bb18be5e2efa0903045e49e5e11123ed1061887e4416520b8105e0827043fea2d3104844a65e12862a2117108358c5f9a24c09b4bc80c44a2e34969d4bc2f34137d2a978f6e87fd42fea0d350f3a822f2692f1edd05218210c117928978fc883122612f0d4b046582a2c3f160bdb0fad8a21a762f08930fb94ac5e724e2d17190b48c5e17d63d17854585f2a5a2f0bcd0b1f4d45e2ca20830928bc7a6c1b36179b05458362c3f160d4b041585e2c49813a1784558d34418613217953383274100209dd0be98f79c2dd21ee906f488c9c117608670b0b82374514e0d3b04a38ac9c14893de7840085f4c69ce0be70bf387f9c1a76173b045d824ec182e0bfb06a38219c2d8208dd0bb889c9c125134e78fe68a39c71cf16930f694a39e13ba17a30f298a59c3cfa08930b338374c1a761f670ba148d9e3e561e8b05d54b59e3eb20b331e7485caa72cf0d4b06184a59e13ba17d305298794c5ccf0db30f3e8585c117609669533c2774197a1ebd05498a19c3da60a5317fd8ce9a50cf080105f385f9c1a76173b049d8351c2d8217711c434ce9e100209dd0be98374c70420bfd195385b042ee21e4504a382d1c1a7608bb060b85c5c4f4532a78be9824ec3e760d3b045d8345c2c2e27a29453c7d1c737609530fe24fc9e2d8217710f48824a24e4f0b210f228ac9e11263e909993c2f342c5d2327847d8331c2f8a1fc504a983022724f08010644827744c4e1ee906f4821b44775262784008277449f62c8705ea830d4146a16350b6b82c3c2f9e0a5f045f85afc2d7a0bbd0b3b85fe4738e1ecd0b1f830fc2d3a160d12e3cf36c5ec139c79963858fc2d3a2f610b6e822ec3f4e1fe70b9d8fe1c6db532c79ba387f9c102e08bb065d8371c2c4e0dd50b0687fe4187e283104774dd1e2fa6398716c3834ec2ef60d070fa38305c7f0e0db305298274c588e160d0513822ec1b8e086706ea82b743ff20c5d0f2c8c9ea588f17a30ba1880c411ce08ef045d87fe441213f878bd18224c3d3a0dd317b0822ec144e08e70b0685d0a5b0f1ec706ea87fe4790d39878be987e0c128609d306e9830fc14a608930506836cc7bd608269143c590c1179) (ReplayFast.packedGroup 6 0xbab069d822ec2d761e8b0bd382f9c12ce091705a5881dc18621ecd0bdf5da4612b62bd70f66945828d2308890f6e82f4c3d821e110ff49d2442d920c490be597c44151608c31ced5d24610020c8904ee82b2419f616fb069d822ec128e1f3b0b6085ba41bd25120af88c5f2c10560a8b06c585cac1b362137046c5ec4610460d38ad88c2e045f823f7706455cc46eec275e1040082224191247e12ef087b342d9a6ac125d085b043d820d193c089504417e26c11054585f2c3d360c49109b85b243eb20ac90655833ec2df60b8b069d822ec1b9609470b2387824160a087106225b0462e5665610b2187d62a8230b8122609104642420c8abc08c22243e8a099905c08bf041916168b054587a2c1a9616cb04a587824afc30b510f6482f428fc365e10fa297082b7c309c10f045af8610020c89049d833ec2d820ac90f608bf7abbc352e104cc83664ce8175e184009d68413b965e18400832243dba17d50fe787dbc3f5e7b810ffc8250c147e0dd5199887b1c138e0aed069d85cec72a2093b05fd82b243e3a3f26a970d8d8415160c8b0be587a6ce9c21fcf2e105d386111221370fac822ac19560d8b05c585d2c1b960c31062490386111231810f6482e0417e21e08bbb0c2004191208af04f79da842cdd5b61ae5082a64d4c2596112e798d863dba0d4b0b95830c41ab21f5906e0835f4cac31e2b0b95824641ab159618f6694584c2c21fcf338054586115e7860b0b0ce73c1516172b0fac8318c426e099b06cd87a2c1b16086b0f558e202d4c37c010fe7822bcd242342f0ff4835642e5608ab05458362c2f96162b06359c182f0c317bf3800879fad0c31fdb1c1d521863d9a6700b830c2f6c15d60e051c1d8215411120bd30bb287d9418920b3304f8829442d8a0af3065452e8610de7001063754e861a961f4b054582e2c17b616eb1c1d82152eb4316e906f487d3c92420b4ebcd0dfa84111159a184448292c1a9608eb05e88215417921710bf50c2f243d920855105887822ed431ff92b50c37544ea61ec7069d824ec19f60c470b6082b24160a0d190bb883112b943080104ee984842dd20de90fe7822bc3e9e492105a79a4843fd21e113590884dc3d360d9b05458362c1a960dab0f55830c42db20a63059c5ac863dba08d90b9587cac15161e8b0b5587a6c175616d9059c8f0043f861765045e8366451fd69219e978f0ba92431ff93890c9d4ca2431693052258486100262812a10881fcb8425a210b6087b04785e09ef0ffc859bab4430c890f9d9ab04117609430b7d8a3fc2d920ac8ae10c7b742faa1fd51c3f9ee02a8431edd04cc836649f025fc10bea87f541a021fdd33808250c3d9a4580afe0c200411121edd05e999d043d9a16cd22609ab042d821ec105c08322c2d16098b0bc582a2c3d160d8b0fc58352c2e560b6b04758256c12961e5b0fed85e6c11b2383b045e821543efa09630b5187f4c19ca0a8905e482d4417a16ac1849d87cec15760d3b045d85aec3d8e17a705f38585c16ce0dd5103b90902898308010fc1884dc3d36179b054587e2c2d96178b05c087b042d82336f057687fc42e11674184449e504426e1e9b06cd85e6c15160d8b0fc58352c2d96082b0bc5830c4170209c10b088e8e43c117941840083224e8820b810f6085b0412761f3b055d834ec117616bb0f6385e9c17ce16fb0b0b82d9c1baa2077056485b24b8824241867787fe410dd5c41966b82bb4193a2f60ba20c7b741916098b0bc582a2c1b161f8b0b958256c3fb6179b046c8e0ecbf0308bd0fbe87d8a9f031e7f380085efc12861ecd30c05ee063ede1faf041f87fe41baa53818f638371c2f8e0d3b045d85aec2cce0c170ff38299c40ed458186fa85fac18361e8b0fc5824ac15563842b0c0c7b7417a60d3d04618330c1ac6095b05ad87d6c15160d8b0fc58322c115608cb2940cbe0417016281be0082664b9017c8186618358ab9030801064490404f60267011e9787b042d82093b0f9d82aec1a7608bb0b5d85e9c17ce16fb0b0b82d9c40ee277f056459c06107e7001051f5ec063dba09430f669c4047a5e17d50fea837d417d61feb05458362c17b6174b057582d6c70760c310fb1878e410a971018ff487844742e08d8a080c7b7417a60d3d04618330c3cfe70010bdf8250c3d9a0d6304ad82d6c15160d8b0645822ac4fad7c018f6e82f4c5bfe08c30661879fce00217bf04a187b343eb23b9106b15c00610020c890b0e8dffc2d823e7f15074dffe13ba0abb19b785aec16860d4305b3879f25bff080106448adfc2d82093b0f9d82aec1a7608bb0b5d85e9c17ce16fb0b0b82d9c40ee0ac90b648a3fc1286277e947fc22243eb22dcf0b95827c4151626ee93bfc26fc2d3a367a95bfc32243dba1ec11e1785f543faa387f041f85874541e0a3f1f3fc5a7415920cfb0b7d827ec1a7608bb0b5d85e9c17ce0967048b881da70ff09430f668c4441be9207f84008222419120dd513a987b1c1a76093b067d8311c2d820ac9058285dc42d920c4505f4835642e560a8b0be58e8e4539d2abf840083224427e0dd513a987b1c138e0bc7069d85cec1976093b067d8311c17f61e7b0564894fc2d820b050bb88b16c4cdd253f8644826dc437608290458484fe3df237de9f1fc36e45c7f0819069c4d8fe1112383f06518a6e412c6176504ad83124151609f114e74e0fe17a60b330fb2821544b9e08ea97efc5b245f8137df98b78229410020c891f678cd7c181e0b9f0fcf82b3c113e0a9f0b6787edc2d820805049d87cec15760d6f069d822ec2d7617a705f385bec2c2e0b67103b82b2475de1e9f0b6482bb412862e37125b4cd7e1112344f11778ee7c2dee1fcf045787abc136e0805060287d3c169e0815054c8f0bc3fd20d590b95822ac15160d8b0be582f6c539e0aeb1c1d827c410aa176506244ee7e10020c890b60824ec3e760abb069d822ec2d7617a705f385bec2c2e0b67103b82b245cde16c9144f8953c10fe0815054c8250c713f29af1bb74a27e3dba3aef057688c7c128616430621820fc2f7e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a30b9182ccc550208bcbb94c36641179572984ee85f4c13c60de30f6956ca62fa6085305f9825642df1532986a987b4ac65322b913ec50ca6193a16dcbe94c2c3416995d29845d87f9ada530cf504d185d32ea530c89041493322ca5308010f9891fc4550959298be9879ec5e220cbb0bb98ad42c253093b067d8c802fc5308890f9c834e413c216d8bb14d16241baa31d705e387d4419766ac8b514c368c15f14a29844487c2447b61708b114c305c122e0d3b0b5d831ec2f4e09fb1e80550a62fa60c9505f985fcc11f20add2414cd484130d7029860b8585c122e0d3b045d85aec18f61f3b04fd9c222af93088906f082f8412f17bc98bd38319c1a760cbb067d879ece11163c9865a8f76a879317a70b6e5f72611121e95050a82454fd9175c98b2e8368c3e9965c985e187dca8b930d8d04e65e7262d560ad93bc45a72617a61fab05ed82ccc19461e1504bc5fb26120a0c490538836129d9316dd056e95b26113a3e90b364c319c95920cbb04689ab263cf61f30a564c5e9c18ce0d3b065d879ec3e6208b105688996a99930c293384822c2a9930801064882a446cb578c994eb8258ab1930c89060b8585c122e0d3b045d85aec18f61f3b04fd87cc4f6122a00aba4c222417a617a504825ed26151616cb05845ad26bf120a7b17a885cec2d3a0a913a445f52611120ab10b58834229a931ff10b625d526171a16a2aaa4df924170165498be98305c112e4988aca4cac046fb24d88a4a4c79ec5e220cbb044e8ad4282930d3b13ec5f92618e21f08af24c2a2c3d167a490f358359414e21e84a324c2f0c12c57a49844485f2c12d644d106245c9262fa60dc70b0b9f2241ba97c498b238331c1a0a1fc4a624c5f4c3d8e17c7069d85aec182e0a673424c36cc113a16dcb824c322472a20ac9044a8f14498115f89bdc482002df1308a90f799b422ef130bd30fd582f6c9e11478985ed82ccaf7131f31045887d4450354b8985ed8a3542ec553898fb18b8ac1a714389868a82152fb130a8b06a5820c2db1308d1140d5362610021f3123f887d442d814589844a833441baa44090f985262618160db2b8c4c33ec13f60d3b0b5d85e9c122e6e899dad85f4a9d130bd33df882d642e561f2b054587a2c3f560bdb05d59dc2416661f653d885f2261bca0db2ae44c585c4f362f60a644c78a41ba9748985fd824a2a91308bb0b7d592263d161e6aa244c20041ac21e610b7c5a2261b160a73187a5c22610020c890f98822c43ea20cd1112d5bc261a4216c0a784c2cccee130ca3101055c262d2208b0b384c79ec4c3616dcbd84c2004185a1f310458823443e2216c0b184c36442d71430985e982154c7e21678b684c222417a60823059982f6c18760a8b0fc5836ac18560c49048885d94127141098ff587fd2fc13095b05ad87d6c15160d8b0fc58322c3fd608cb29045682616663321045e528263d420830b904c25d42fe9520985c0988262fea09a104185f0263e620af91cb0831ea98130add06ea8299c2d7617c6a204c2f1c19761e7aac04c2fac3fd60a8b06c582f6c16b628a0a004c2ea415b97ff184ee858342d06090ca7f8c22242f9673f10528831228fe3089104585efc63d6e0c0506a75afc62d2e0c05062b5cfc62d561fab1cb658fc6194608e505995f7c6685e0cc4aef8c2d4c77ee2abf0bfc87b7417a65371059e85cf415c61ee3049985cdc149e1eaf0fcf82c94ade21ecd39b8821faade362f104b794ec43ff20bef040a82a646ede24d131b058bc6e6e2087f04a19c404cee20c31041882444dee20a8b0b9587d6413320b812d8885a2c13e20c150f45835ac2d896f7184448322c2f965771944b82e02cee30d4b0ba582a2c1b160c8b04558983ae6e3700106bf54dc6a8e20c0f05cf82b3c16ae089f054f85b3cd8e208a529388267ce0021e9f04a19e9c459ae31dd0488830c41a96174b05458362c3d360bdb0455962c2f4e30801057687c745ec22a0f1942549c6175e53b10ffc835bc50624c70b638c7b3498e31e9f38008267aa8e3088905e982c94ed620ba50bd287d5c2c1e1ecf06e78317c15be57b10f668257ce0020b5eabd8d0ec42f5e53b10ffc82dbc1532636105459ab42a76308012b5083222876349b10618878447a5e0b5f1a1783314e0020bf104af82e0412864410a4d8c352c2e960a8b06c587a6c1156213738808f4bc3eb176b1844495cc4a0620a810b40827841bc217970f1b9a2c4c5631fd12158c352c2e9608cb05458362c3f161e9b05ed822ac3eb658b19c1d942c2d1631ecd06eb9c0042fad50b18f6e884dc11b230970bb19bcc63eb21f7d3b98c340c11795731844487b743d020981055885ac42dee178f0700878242d961ecb04e58372c15161e8b06c582e2c3d360bdb049585d2c15d60b5b06558e0ecac627a31109b823643ec61f7d048c558c63d9a088f380082a3af4630bd3061882a3ce002088f1a4b87d8c3c720823042a9b0c6142a0b32a618c209c144e1627069d822ec19761667060b8219c102e2076a818c7b74b1a217690fb4823a419d20ae90b9791b4411120c8933688353c1ab2172b0455832ac15160d8b05c585f2c12d60bdb0ba582bac1b9644d11c1d830c4189216c905e487b24145e0ac9042a87c24102a0aed0ba787fe472a166d1a568835628da31ecd04179c004145d6ad184b58bdba95a308890b9587cac15161e8b0be5825ac175644d10624824442eca3c00a268c27c4182a0cc4ac68c7b74b6c21e9506ca82054142a0c1539889a9442faa1fd50fe785cfce6a20a8b05f592184ce024b5184a1837d2e6a30889064482f4c2f9616ab05ed831242db20b330b648244410460ac90b9c833ec2df609fb05d5834ec117616bb0f4585e9c17ce0967048b82d2c40ee0c312d28c7b34107d6a51844482f4c8d2257911b578f4bc1ab21f59040c884dc3fe21e9b06cd82a2c1b1616cb046d828ec10561fdb0b848782418920b330f768372410463d20abc8c222419121edd05e98230c158608af3b4882a2c2f960c490b648244415921739067d85bec13f6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f8b0b9582fac2f161f592cfcc5fd4b3d23176a4fcc7b74558208bd0bb187a64d1317ef98644830b4ddf30add0b2e8797483720ac8b37ccb204d9b217a7045d834ec3fce0c17297cc274cc5f30dd3217cc27742fa60c930f89933e63cfa085306d9553e63e2630d0b27cc277412ce1fe704e98374c2ca63e80b87cc5fc4f13150f9844487a6c1b360a8b06c5823ac10562302bbbcc59dc125a0c3eb3bccc2c4426d4779a0dc822ec3e76164706638289c12ce1fe736bc919e4eeb21e76b6bcc200413ba0c35051a859dc43b60c3ebcbcd85e41baa0c890be982f943c52201ab0bcc5f4c3d8e17c7069d85aec182e0a6706d987a742db946798400827742fa675293114936e41b661e9d05f285b742f4e1fa70633834ec2e760cbb05fd82c5c3cf60929270c87cc44cb636fb0f3e879842cb20d050f2983092ef731e7105c055ee62fa60c9d0b6e85e9c3f4e0d3b0b9d8305c162e0db305f287c4c9c323b60b6dcd694414ed4db98be98936cc4520db30f4e82f942dba0dd50bd39ef241a7616c70b4a506e6b91217d2bf5cc27c43c125cb90bc99b4e2ed73172b0455832ac15160d8b05c5831ac12d60aeb06e59b4e410aa1e092e5cc22141c096cb98be5820ace9730a8b06c585cac131678b986cd9c2e2b173089d0f565a2e615762e5b0f3e5c2e68f321edca85cc7d64690a6958a05cc7f6415b17f3984559dc62be730a9904e25bce6185a58c8a79cc7adc100a174eab9cc7d6494121f98a39cc7da411d20b58ad9cc5f4c185a66c92c649d8a4512216dca19cc2f34e3117d3984a99d3a2ba730b1506ea5b4e6142a16c4a69cc2a9c1b4e0b2d05d6594e61a760be6a29cc7f34111e59398484998e4927316cb04e58372c15160d8b05c587a6c16b6081b280c5d8e619125d590be9598e63f2a6558a31cdd764afb26cd9045d87b7490726c393574588e613ba4a992a1c9146412196c398f5287fdc1432240caa1cc2004ffe24a9904da87834d07308f50b60520e63dba0b090b658372c15160b8b0f4d832ac117a7dd9046c55f663dba0cd51ec09f5242df616cb045d82a2c45a61e9b045e9f76612fa0a190ffb937662d263b60baecc7b74140656d9066a8f604fa9216fb0b658372c11760a8b05c59d3a411360cab0f499bd643eb156d984ee9b364117609670ff3879f4a1d242d905849c3642d9542d984478324cb9b34a9906e95b366191217d30b7d8219c2c2e2f61056e82274193a4d58a46cc2574159170d985458226c3cea795904b65fd663cfa0db50b605bd663e06096ca7acc22eceeb309670ff393a62ceb30c890be98599c12ce0d3b045d85e9c2df6161717b082b74bab3169d054e9356675c20ac8baacc20643f8616fcb2acce0ece5d20bdabcacc7a4cf9d15959a54c87832d2b3099905c052566100237ff28acc5d8498b161598645834ac17b60b811c1d825c43e1222d30f658272c1b9638f70f458362c17161f1b052d82d6c19561f5904b89d16298b31f610b605d1663dba0c011a42820843fd21f9906818258cb6d20c22a82cc7b743fe217090b658372c15160b8b064587a6c195647998fac826641b323136b5ccc22243dba0bd305d285e943eae089f0ff885c242d960dcb054582e2c1916096b0f4d832ac2d8a77690fc982664626d4199860c82864bd330b81374cc2e6411794e9984ee92a64add20dd30f0682434170608030f3e52a66776e09dcb94cc205415327768b14cc27742fa61e530529879f42e260db2ba4cc222412be088f06eb83122f133097105c05626618a20830b44cc834416b548998fac82664a501509985458362c2e56098b06cd9dc62de3364890f9553c66e4120b80bb8cc7b74bc3267198fac82e6411b20a19045e5ac662c5a08b0a58cc37f41ba57319860b87f341a7643c8a18cc32d41b3a09acae8cc264412516d1985ba833b29a330bd30599898d4971165198f6c833e28a331eb50f3e5e466105a0b76ac8cc59ac3cd60a8b0f458322c3e565e18a08cc30542d897e198f458252abc330b81060c823629c3317131c1087dcaac3309dd0f298274c3d060c24ad0cc25b411360a8b05f585fd2a4335de904cc9860284333d6104ee5f0663dba0a19060c8c20298333c370bc55d06617a6098b2ab48362c11466768ac0cc5c4c16860dd2a40cc5de413b1701985e6835faa03373690fb1580661b3a1faca00cc36441b3a0928aff4cf80416656fe98be9833ec13f60d3b0b5d85e9c122e0add0b6e85974512173e984b987b4aa7d3165d31f4c7c4c1b6543e98f4e87f345ec15de98fac85c9418621759041883704dee20911048c567a63fea0821046c527a613ba093b055d834ec2d760be705b38eedc13a54ee9849689c02edd3162d2b8455ba63fce74e906a18274af5d30c51042885a8ad5d308bd3da487a6ae5d30a8b0b659f522c5d3092d045d8ac02f9d31e6d0bce9d3a44dc20adcba74c277412ce1fe70f3e8274c13fa1ed2b474c34ec2ccd48e98fba85b02e1d31e5304e9543a62d4a0c0f06cc87d647cee0b08b7b4c3714132a1ec4bbb4c2c941989576985e682a3aced31fdb059951da6182a0c48bdb4d9b242db95b6985e985ecc18e60cacb9b4db9a42ec5536986458262c15160d8b04ad9a1843ec54d69861699b2415b9556986458262c15160d8b04ad87f6cbcd1496985f587fac15160d8b05ed82d6cbcd3383b0bb15b9a63dba1ff517cb85fd2acd308890f6e82f4cb9527e090fb185d8ca7525fa905458322c3ed61e9b05ed8c55c17020a89203485df4510a08bd0bfa82c8c3fd60b33068a9a22280d322310b508ccc2bf53088906a585b2c17d65ea90418830c43e1217f50454826843d922fc0a9d4c7b74cb521ff50bfa85df412066aa9054587bac116965a985f587fac10360a8b06c582e2c191631570ba58372c81c20c30af54c222414960d4b0b65823ac18621f09042a878e44eed6aa98f6e8322c3d360b81045e82fc42efa3330ae54cad943fea0beb0ff582a2c1b1631573c54c5d2c630158a984e887de2d15309dd0be98278c17c60dacb054c7b7417a6) (ReplayFast.packedGroup 6 0xd4b0b658252c106260d50b8456f5616ea085d056e85e9c1a761e270b939f4a2fbab267b0be95775611766dd5843389facebab41b91748557563ca20aa30bc65175611121ea50b528287c153e1f090b84829c4747141d5a61892564bdab7759045d93b562df64154bb6ad8b5411b156d58b529c2e42ead46d58fac9535411b15ad5ab94833dcc5d21fe6b96ac3064d2b152d5849693b92c5ab1edd061892264ee32573906e083774123154d58b8487c241b4217c105c0563568e721edcb46ac34942e4a1f9921aa543569d124f38b06ac2ca416a140d5926885b2afeab1e252faac7a942d4a08cf056782fe42eb247558b95979243e555b55849d87cec1a7608bb0bd385becfdf14355848c85d62faab72550f84575563dba0c8b0f4d9b152eaab1edd0f3a930649e3145558bfc964e2f2ab17d3061698552d2ab0be70f695255619a21f78b8aac30b4ec5151559ef5831eac2ab75c934245055610ce7ef8bf2ac32242fa60865063283752ecab17090f849995611120a710f388bba2b4ab089d0f8987eb294ab62550b845c956111217f119345895611121f090b388b75c5dd16c55845e835d41701745586a68d4842e4d645584d082e0288ab6e9504185e156ca721f46ac2adde54d0ab74190be194da2e0ab0beb0ff5925a415160d8b0f4d82f6c16b660a8bbcac7fd42fea17351f6d51e56e8ca1edd2fd2977e411794b95853a8c202e72b0a75045e54e5611121fff064082a042d021ee106f082f842fc2084904cb85e5c11ae16d7041b828dc126e1f3705008362417f26294b74ac352c2e9608cb184b82a2c1b161f8b0f4d87fac3eb67368b94ac2a2c17b6383ab14ac2294b92942958fe182064a7115c958f6e978541416383b05ed87f6c15160d8b06a585cac3dd60beb06cd8d2843eb208d90b4b82fa41ad25d15045e87a643e060d990b2b82d5c100a16a506169f454e48a0dd6be8ac58749dc95d158f6e8206415fa0a19062b9afc412ae17d7057287a943c5a169123b282bb42c3a1ff506eb57856d8ca0dd733728d2842d2e0d6915e69105487f20c5735f882074111659650fb182d6c1b1608ab046c8286412ae1ea5277251056e9ca088b27f285cacb1ca0a8b062b87a6c2c3a49f90b2b97d9485c94fe5840087b743eb208d9064c858749dca0a550f5285a9412ae0b570bf482a641b320c570b2b822f43d360a8b04ad85d8c1a4616d10b7c8261c1b0e0d3b0b9d831ec167651592ca453b9692b24c3127ac8ac02cdcb0d4b0ba58232c15160d8b0fc587a6c11561f5b285850b962da217d70b489ba245db61730ba72dafc4100a16571a1b927e2f1cb79793824563963dba172b045582a2c1b161e9b05ad96c1411795f6584008585ce05208bb0fb085d84450947659a0885a742dba17a70fd38319c14ce0d3b0b9d832ec2d761f070b43879ec2f8e0cb90b98920641ba959658f6e85f0c3efa08d90beb85cac11560a2d05458362cd392174b0b2b8d2843ff2169706b485a442da217310445989963cf62f51065d85a7456a16c65b032827b4e8cb1edd343287d8c521a0b5b057e8dd4ad0cb1edd0bbe87df443b21ff4b032d109418ae0c1d39d257e963dba57a504818340c522157a58f6e85d8c92d20b5b0bfa8362c3e063f50b9d2c222ce64a6f250bb18256c1ab60b5b0bad87d6c15161e8b06c582e2c3f161f6b0f4d824ac115616eb0465927e43eb208d91a508595c19320d99048c85a5cd7e20b570b82835a4162a0c2d0b6885a94e94a08f31b9c90e22e94b7249045d8bc6c2c8e0cc7068282004f2f25b390be29252418c21731044885b02de4b1edd04818340c3eb21f2b055587a2c3f1609eb060d9c912e64b1edd045e87a6c17360a8b05c585b2c3c56172b0b3587bac17d60c5b04ad829ac3eb208d90fb192894123141258f1685a443d720a870b43834ec2e760cfb060b87e9cb44b16dd3512dd8e415b94a2584f687fd418460bd3053985ecc116a0d7106c2824242e8a0904b212c5b443ef144258f6e82f4cf38a7fc50fb185d8cb60a08230b7996822ff8b1edd05e987ffc12b60d5b05ad82a2c3d160d8b0f0d82a6c3d361e3b04f5822ac3fd608bd0fac87c0c1a0617f50bc687e7413e631a0bce2c22243dba0bd325a28320410921737050082c04a18a1f630bb196c1410462635045e87a6c13360d9b05cd82a2c3d160d8b05c585cac16560d6b0fed829ac3eb208d9059987e642fd20cf30f79838149a9150c58f6e8256c1ab60b5b054587a2c1b161e9b04f5822ac3fd608bd0fac87c0ce4894b458f6e82f4cfd0a5d85057185b8c12660a3d05199e1143eb208d90ff4949142ec6464505c08322c13160a8b06c585b2c3dd60beb0415827b43fea4a29045a519162f427445054587bac17d67245ad02837d2a48b095b05458322c11360b8106d085e841ad97445850d8786c2cb60d0d3dfc5e1162e560cab055582a2c17161f8b06458372c18364f84afc2ca584176a37aca7c2c27b4ef0b17f50ffa87c242e121fc105d082e02d70b17e904b282364de320984b1c2c7d6411b209991deb576163dba69850fb185d8c13da5df9045e9b9a41a063110b4c2c7b7412b66a0516e85461611766cd8b0c2c5a943d4a1feebf42c222417a616b10f58826c43f120a4f0b80942143d36099b06cd8d0dc15161e8b06c585cac12b60b2b06b587f6c3eb21f630bb196c1410461f991b40833ccda7150858f6e822f4b60a095b05ad82a2c1b16089b045587d642e061f0306b656c163dba0bd30fb185d8c10460d0305918b59afa0b42190f4185a4cf8914d058f6e822f4d40a1f630bb18208cb20b08890f6e82f4c117a0b23068187d642e5608ab05458362c17b60aeb059983694174a0854ad02c5cb411696a0584ad82d6c15160d8b0645822ac3eb208d905cc8ef5a980b1edd0f4d8266c2f360a8b0f4587e2c2e560c5b04ad8246c3cb6178b0fac823643ec6176306819efe417021fe906115efe63d4217a10b4c9d52297f30bcd39fcd9d64cdf153f984558d2144c6143f98fe1820646f215df98f4d85e6c1516))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1743056953bb695da666d397655bb6191216dd38c490632f5db17310fbc85a443db14aeda4769cbb6cd926f393176c3074dd1142ed84008234415a216c1148d97cb2e9db08891c7b85c243e120df10be0831c4cde948ed84008322413ba17a30f8e83074ff6a67590b6e9c624fd1a16c10bd38319c11a20c610b30834ec19761ee70f3d85cc415220ac913ec8797414aa0a95046699be419060ba2b4b6c32242dba20450bd38319c1a760cbb067d879ec9cdb1f31045885d447f91666d8400832243e3a0c1d3fda934342dba16c10bd38319c14c20861069d832ec19f61f070f3d85cc42d220a913436c7b64159208950fbc541b615224facb036c20042f4e46ad069d831847b814fad8400832243cba165d35d682b2414c23fd8b5d6c322413ba17d30b4882a4415920cfb057d85bec3df609fb069d85cec11760cbb0b5d8249c1b0e096706438245c3db20db3067c8213413461e7d05da99ab614460c8ca356c32242f4e0c67069d832ec19f61e7b0b9882a441592089513ec5b2b61522169d0b98831ec14f61e7b069d85cec1976098706938319c19f22adb042683372be5b0c89049d87cec1a7608bb063d8249c2f4e16fb3596c2b241522169d156d85cc4189a0cdcbe96c32ace1715d2d8444908b43e1217090b3889f3cb45a615905c08bf041516178b0b9485cac11d6095b0fc58215411b2179b051c87d941032590504b1568b611120da10f7887d6418923d170b95508b63dba16cb06e582a2c17160c8b0f4d832ac170208d90fac82064dd31482d8b4e82a7415920db3044a8bcc4726227d8b7e6c2b342cea17f4bbe6c5ce41b820d38b3e6c22c43e6208d12a6456f363fda2780b5e6dfe34168d4bcd8f6c87de2e79b089d3eea54f36db9a17d2b1e6c3224a86a4d692ee6c32747f016dcdaa1a95b249ad175cd8f66826faab9b08152f9c597363c9a0adca2e6c7b741916178b054587e2c2e56179b046c87d6414327728af66c27ece31216bb048b8b002ad9b0815054c90c249fe17acd84ad82d6c15160d8b3966c7a6c11563536b166c32242fa616fb04338f6043c3a091d0bae553362da27c08b266c2004121a1e0d0b5a923a2d19b5d4d3de497e24e49a5928b066c79342f2217210b0657d363eb209992f0c53d363dba0c8b0bc582a2c3f16172b04ad85e6cbf0208d8b9a6c2a2c1b160c8b04e5822ac8da95d4dafc49ad24ea522f50baa6d0a543ffe49f934c28266c1b3617630f458362c1546169b0b0d87e741a1a4c04b726d4864ae714e4d845d9bdd2ec9b37d128fa55936686e303b1c1d90fe493f15a4d8f98825842d814a4d85ba85832e49b169d0b6e5493610ba6d18b126c7a6c17b660a8be26c37043d420b80b626c5f2c10560c2b05458362c3f16172b04ad8366c1876504cb826c230cf901504d9c1d85d8cbf1a1f62bfc6c22eccf195f8d8f6e9bcc4be214f8d84338585c58026e88b3c6c585cf319478d8400827743c1a090d0fba85dd4156a68b90b6050e36f6ea7fb516008305c2c2e0d3b045d8209c12ce69b4bcc6cb004a469598d849d87cec1a7608bb0bd385bec7701418d99c082b72fd1b17270f93834ec2e7617a7050b9ba22cd1b37d104188222453020851237a884dc544276f4b146c277412ce1fe72b7492a643ca633b706e955236141a16f9055a8268c3cf9588d8f6e90834856251f50618820c49c1a1651062891bd4426e530d0b91982a4117a744105ad82e041b1608ab1a4254c362ec6556905ad82e041b160dc112c953436130e0d87069d85cec2f4e0afb050b96892d21b17a7056e5243611120bd30bb187d8c18721e390b1c9be2410a94e0d85ed85f6c3fb60a8b0f458362c3c56172b05958262c1b3621373b6a50836e01a7c0d9c1d82f6c3fb60c3b05458362c3f160d4b04c5830ac186269f504185c036cdca0c3104189bfd4426e43f926825bfd61b36179b06c587e2c1056178b34fa5efd615ba48290fbc5afd6145a7fb533ac948d4953208bb3dba977d6144e47b4b6fac2f6c3fb60a8b06c585cac13160d9b109b9dc62d3eb0889048887844aee151f584188222453020851237a884dc616e76f5982e8c604189166f5af88831228deb088906cd85e6c1b161f8b041585e2cc5eb0c4918c082e02f9eb0b292df0573d63d360d9b0bcd82a2c1b161f8b0b65820ac2f167654b47ac30c4106209110f089bdc2c1eb09dd0be98324c3e262e66b7bac289ceeb14f758f8e832d42dba090d1e6d8219af6eb0a2d33ac948d4ff6a08bb05139a6d2c6eb54750f8450dd62fa60dd304e987c4c5ab54d7584ee82f9c2fce0d3b0b9d8329c2cce09a70596879f41926617585da87ab282eb1e710f045f9d61b6656752c0c879f29ceb1f1d065a87ab2aceb17d30b858342c1b657a75845d95ba2b4eb098d293a8249c7bd62c00a93ac5b747e42098ca13ac7c242e1266550b509f6242f95747584b282152a8eb64890f65591d6426e66e50f4d85e6c10620a8b0fc585b2c2f1640759b2587822ff6b1f3b19b6822ec2df616173b1c8bd82cf6b4a9923dac2004196a0a0d05ba87dd45822301aa9dac5d8c1516165b0b515f6d6d36a5db584ee87c74196a160d3ff882dd43cfa0b2d04fe87ab2d36b080104ee824343c1a0ab50b5a9a0e43cf95eb5864487cec66da08bb0f2e85becfbaa43e9056456ad63fe21e08b55ac28fc996a0bcd291a822ec17767cb5840085b842f020ae0a65ac28b4e96b67592c5a552d616a20bb9063c821e4861158b5a54c92fe2d16b0df505f585fac3fd60c1b24b482a2c3d160d8b0fc58792c2f960d2b05ed8592c12561e6b0ba582bac16b60aab1c1d830c410621f632a9a82294bc695535844482f4c47921651221a8312411ca17b3041187b24d1aa7a350fac578d611121f59046c821e42c720b51054485c42f46b0855046c87e641a8a0d85048c548d62df608670b0b9a8945ec15c35969098a62d86b55d50f289f6243c35543586169eda2c86b4c312f6a510d617a6094325a882fac92d20a8b045191e22c06b51590400500d6111217cb0fe582a2c3d16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc67069d832ec3cf67f82a111d908cadd97c23844482ac42d6209b10fc78593c8c7164238b689910a8847218506445e08e1912543533e6935a42d3a0c7b0f2e88e4280471e9b0bcd82a2c3f16172b0bc58a8c2af871f3136c4822c28f871edd0ff48206461016bc384449635445a6172b0655859c415160b8b12eb5b70e12ca17e9046c88d9c127165c38400832242f4e0c67069d832ec19f617270f3d85cc419220a913b8182b242cc20c610f2e823344fb20d230ff285c54af920b570fd582a6442417cc38b689910c91860d3b049d833ec3f8e1727060b8225c90867b82a461c200419120c7b04938345c2e620c91054885a44ee06166105309750c142e1e17048b85cec197616bb06c38321c13f6686caea1c322413ba17d32521833742cba1e5d06d982b2415f616fb0f7d85cec11760cbb06c38259c190e1ed9067c87de4109a09a3062a879f4766266aca521c5f4c16ba0a9d0f86836cc169a0c9506d18229c2df216bb0fc35910e18ce606d065d832443cf61730a421c32242fa60b5d24165810e12320ddd0fcc5fe0e3e6208b1064882a44ef070801309483222cf071e1706d951e0e112a0c68bdc1c5b44c70617310648941b4c0da0cdcb1c1c2004191209dd0be9831ec14f61e7b069d85cec19760cfb0b338305c17f60d27058b8319c19ba1e5d0b2e82b241b660be505488816cfe061f710556879f42d8230d104d182964c10542838f6090cf2f9072ad70fac5720ee9da6702b641c2c543f894c8385c087b04bab954838f838261c979944838f6382f1c1a760cbb0f838261c3cf67aecb041c7c1c130e6518bf81cecc41446098cb781c2b34e0aa6fccbb81c846c10015703a82c87a7ace0708890f6e898c471ee0d8b041582bac16b617090f84837c4e4aa0c49064585e2c13920a8b0fc5821542e56179b0fac823643d321fb93c645040e100209dd2401957f42dd21ee904f4837a413ee0bcf0657826bc103a088b366c822ec168e62bd260185b44d1b94c03a82c9d3b42d9e1f4f0b5282c54b0071f791cb0933f290070801064487f8410220c110fa482cdc196e6dfd040e9d3b43cae5bfd040285cc2b7fb0c7b0f3d834ec19761727060b8319cf2aa74ed0f2b5b7f63daa2c0128aa85cc2abfb097f2cfe597f610ba5bcd05ba9d152b3fb080104ee943f4146a16350f878797c3d7e088b0b0e9d3b411de0805337ec5b44a0b2169f0b5282c5419124cfd069d833ec2e4e75c905a69e5e47f014cfd8644831ec3d8e17a70b98837542dba0add0b149bfa47f0150fd8b479fdf4100a793cbfbec222c2c3a17d324be91df42d664bbd2d6a51df6eafa1f310400823442d82093b055d834ec2d7608270bd382d9ccb9a7c7cbabec31ec2cf60d3b045d824ec2cce0a27311c525f6c06a093b0f9d834ec11761ec70bd382f9c2df6667d204e9fbe2ccfb4bbd2b94519f670760bdb0fed82a2c1b1616cb0b958262c8da9427db11494f32f8fb161d2cac571f6953269b4b63ed9cf4c7914c7d8f8e85b742f4e1fa70433834ec2e7608bb049d8329c2cce09a70513980d4fb695fbd84ee85f4ca77a09e305f192ef4ae5217e70b9d8269c9ce94bbd8f529bc743e3d53bd840082774cf1a7fb533ac9343411760b47225e85ba43dd209e906f498af419121f1d065a85b742f4e0d3b067d9aaf4c67a1f4f0b6891ab4d95a1f7906d482b22d57b08710f388af742d260cceb15ec2d5411aa0c0505a787fa445a608710f3883114199d44bdb01a92a64871958bd8f8e96cf43d5a70bd8b4982bc2a17b0a911708582f6100209dd050b97d942e761ee904f48361cc849673d869388f042db97b3d840297e22b67b1f1d040e832d4135a3a8517b058cf671ee1f08a19ec5bd4faba1ed50b2a82d5411aa08050602964f4f27b74ed0577564f6191217d30f8e830742dba17a70fd38219c18ce0d3b0b9d822ec1976093b0b9387b9c1a8e09a705dd87f9c3cf6572927ee9a0f4b7ba0a650bb78e3dc3e1208710f388307c2d261644b41ec200413ba0c350b1a878d4197e16bd0f5687c4c6db54fdd8400832243fc208110b20833841a615bdd8400827742fa655dd063e87b0c13861eb3062785b0411a2675d0ba65577610020c890be985e8cedba091d058e8263c125e08b30b6082344bdbb1f4d05a6833d4174576dd840083224d5ba08c106d887ec4bb396add860e8b2042f4e08670633834ec11760cbb049d833ec2e4e1ee70ff3879ecae5248dd346edd3b43e9d48dd84008322497f216c1046892d74ceba08cd0f2e85974af720ac8b3aec200416c2166113ec82a441a614b5d84ee85f4c2f460c8336f69d3a2fabb088b2eaec27742fa65a5d043e831f43d8609c30f59826cc166e0c4f04bf9457610021f1d060e85b74a86a17a7069d824ec2e4e16c10468859842e995a5d840083224cf3a1fe1040887d2411920cb70b98831ec3cf60d3b065d8305c18ce62ed0feb561763e3a0c1d2a1a8b20491da42ed3036501763dba3485046c87d64117a08210f8182fd2cf3b0801064493a7411820cc106d887ec41692174904a785a3cbb3b1edd04ee87c74183a2f61045d8369c12ce0dad0b498324c101e1e7d2e7a879c4140608bd0f0c88b4a9d3b0801064485f4cf13a1e1d048e82c74125e093f066e85e9c18ce0d3b065d824ec2e4e1e7b0b60823443e62166105a65e276ee3a175f060e8b20414ce16bb0be390276fcaa1ea5060f9bc763ce20c1911695dc76d43a162f05bf858fc10020c890be9830745e366cd90b60822ec11a21fe7248e834ec2f4e16dd056e83274113a1e5d0b2e8efaa923b08010644833ec3c4e172731e682c342cc20b4d0f2e85974a0b20ac904cf85a94af716a1d840082774dfda0c350b1a878d43d7e16bd0bd187c74183a2c8133c687e9c1176173b06d38349c15ce1ead0546832343e26169104915bfb610024ded04d78250419121f1d060e85b74cf1a71890633822ec19760bbb0f3d8338443096ded85f982e8a9bdb09dd0be993bb4cbdb09e306f182af41b7a1f1d0bd1830742dba0867045d8239c3fce) (ReplayFast.packedGroup 6 0x1fff233e9c3cc14de7af32cf982004191217d30fff9a42c130e0d8705c385e1c1a76173b045d832ec18f61ec705238285c198e0a070b98959d414420a9106ea9dc0c15920c610530831a41aba0db3282c87b941b3e0d050be25a42e1002420b3d0585cc41442770305309120c3ef20dd50f6c959d4190e0cbb0f0b5e82e18f61e7b069d832ec182e0bc72b3a837528417080104ee85f4cf7e61731063d829ec1a76173b0f838599c182e5483069387b6414c20af93b818268c1b4609210f3e836cc1446177304c65efce100217d30fff8284414427703053087de42df20cd90f6c8368cdb860c87048f832ec3dca6782acf9c200419f60afb0f7d834ec2e760cbb063d8361c190e17310f6c828843ef20a613b815ebce11121fff0ff282c541b3e6cb92c79827c418921765042a823ac15d60a8b06c58322c11566384ac79cf73c2e123e7731c25c3ce10020c890be985a442e620c7b053d879ec1a76173b065d833ec100e0d0704c38305c112e0bfb048385a1c1a4e0b1705e39b9cc18aa0955044a8325415920db305ce8788c3ee609293f8187ae43e420845044c5b9ce191217d32b3a8375413ca0de50564836cc1aba0da306348302c2df2448905e296ca2b8e71fff0b5287a941b3e091f3239db2e48b9a5cf52c39dc2e419560b8b06e59d952a0e70af904d18368c3cfa0db304ce9fc0a9f670a710f845dece19121e69053482b228f670d6906169b4cc2d1e17d70b1f82dfc151e162f0baf825fc14fe0b5f0feb9bacc3c4a16a50f528267c3c3e0bf922e690a0c17025cf505f88ab5ce1716eb385fc91acc100a0aef3359c2294a32546b3be998222c114a0c1d366c822ec5e361fe7239999ccc2f4e0c67069d832ec19f61e270b93879ec161a70b328c982bbae1670801064485b44eb9217312bdc82884159216c10b309588ace674ec90be951cce19120c17048b834ec2d7617a704fd98cce15ba5dcd0b6e5f4ce11160c1d213e5b4ce114a6a32a699d5ca4ba522b00aa99c305c1a7617a72b765e4ce19120c17048b834ec2d760c7b2319584ce10020c61053082892bc67080104ee828d42c6a4922ab19c20043cc22550a319c249c2f4e09fb35965a8cefda61ee104cb85e5c11ae16d7041b824dc3e6e0bf9060e99e34ff6a5ecd045d87f9c111656ed3f4685e9c3f4e0c67069d85cec19761f070f7382fec2d0e0ae70f3d82004191251d335119908c2cae09d932e1828c410c20ad10b6082b24124216210f1085a749d4609293809969d2a3a7165505aa82354da257ed3840083224faa64453065882d242e92090f06278253c10821e41044590b4aa5a70df70b4898d4a85a77f530b48837dc1bf20c1d27a993e3411760bbb067090a0cc1a617f70b689394c3e6160d3bdf18e0ecce057f53860e91d4c3df24f53840285fdcf7c6383b39a951d4e9f1a08bb05dd833849ca608b0b9a9d0a0cce05535385fc9bf8ac6a716d1272985cc2faa70801064485d043e821fe10408830443e9208c9059b832dcdbfa7c53046a83014183a4f8d045d87f9cb4a54e53863d879ec1a760cbb060b8319cdd115a53b92985cec3f4e2c80b929c349c15ce4a630f8e87a32f8a71731063d879ec1a760cbb060b8319cc5d9445385fc9614af0a77cc32b765614e10020c890be99ca4c3c3a091d058e87a3c125e1f5f049f823fc2e6608b30445833742f4e1fa70633834ec2e760cbb049d85c9c3dce0d270573879ec8326521328c985bbc2da20b4d0b988598450355193bdf18e0ecb905419384ee85e8c100a0c05234982a343d1a1ffd049151a4e100217a30648858c4bdba16c0b949c222417a6761304d282e942f4a0dcf052f85b7c17be5913044583074fbc656ed219c9fa34cf1a67590bd387e9c18ce08bb069d85cec19760da70ff387b9c182e0bfb069382b9c3cf6751326898595416aa6d13840292b8a9a27642339715d44e11aa16a532118227c41de0b6eac89d784c3daa165505aa82354100a0c05060e9538abc276a2326098b004c5d9761384459404aac270c89060b8245c54360d3b0b5d831ec13f64e6ca909c5e9c18ce0d3b065d824ec3cf65812a609c305c122e0d3b0b5d831ec13f64422ac09d5f0c1001681386e582aac8da9701386aa9298aa0275de30b7b8783c161e0c1d3e115bf8e3dba0acd382a961542fea5df939ca5ef8e17b61fdb05458362c2e560beb06cd901744c617de3acc683222bbc776e3060e919f48bc608052e4185dba8bc771e33f2a85f1c2d760a6716405c78e3d4a16a5060f8327c8b9a4c8305f882664f90576e3ba9183074d5c566e38fac8236467821e9923e15ab8e8cfa52e2a571c3014cec572e3b4519e08aa5c77ba30b2a82d5411aa080506029ad8ce9c75c830fa75538eff6a678d2f6695bb4fd1a08bb0bd387e9c18ce1fe7069d85cec19761ee705fd82b9c3cf667638f8e92374a2c60c9120315ad8e8f465263164085e9c3f4e08670633834ec2e7608bb065d824ec19f617270f7382fec15ce1fe70f3d9458eae524a63246e8324410020c89069882b4411a20ac90b6085a74125208a12d3a5298e704238d11db05498e12621f1d164085e9c3f4e08670633834ec2e7608bb065d824ec19f617270f7382b9c3fce1e7b2031c2004ae5248dd049085884a4ea37ad1c108e3428f475c8306f75ee8e100209dd0be99568c18fa16c30f618270cf0461f1d28ae8324412425274aad1c2004ed4609af062082504cf1a5ecd2b76822ec18ce0bbb065d879ec19c24422a751c2794197176a384ee85f4cf04665ed33c696a8eceb25ecd2b76822ec2f4e1fa706339908cb9470da73651c34ec2e760cbb060b82fec1a4e0ae70f3d9a28e3e3a08010644827742f4648ed064885ed42c4252750b9882a346f5a5a550bfe82b44189a0a4d217c9952412460ac9062a90062ba4708b11d0d9a5b29a4771230f6e5d48e100209dd051a858d4197e1ebf060e9248ea17a5e22b891c2b34e0aa6f032c2a92e542fe95e23864497b34fd1a0ac92b11c2b443cba0b4ca311c7c7452c270bd04d65a88e2f4e))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32d13b8c56eeed97245cd2c3952eee2fd208d9116997c442e561e710545908b419167654baddd68b4170155bb8be987b942c5e56ed268685e9c1a760c1706d99d38c83770da3047c5faeebbaa0b46af5dc2384177608bb33c6858baad77162f2b7699e342f4e08bb069d82d1c198e0c1711db58aee100209dd06e89f46cda760ac10f74827a42dee0dcf045787abc18820c2f04968229417f2467d3b9d820143e9e633b33815dceeb67616a50f5285b3cc8e60ccead9dd720c3e9e5d3b058a941642d9d633bafde9040a86770b1524aa88c9aba7716d12c015b4eed2760b0f0bc78293c111e092d045282fe4f845693b840082774b1366a3b051a858d414be08bf3bbc8229417f2467d3d1d99bf4b4757a3b8402968eeb90608eeb51dd876c3c4a08d522ed824b495366c3abe1dc7a6c115670b8b61dd3ba4c45208bb0f9d8289cb7b60801064485f4ca86a4d690f2e859741b661e9d0564833ec1a761fbb063d822c43e626529306656f6e10025d233a4d9a5b2e7b71f59046c826641b327c18beedc200413ba7c7d254c85dd43eea7f5904865176e12be17bf05fc85a943d4a1e9f32398587ac3b708a505fc9216cd0b6095f0bdf9716c19de0805233e8df34b6aa4ed50b68822ec2e0e0cc72cad9c96cbeb6172b065582a2c171617cb06e585c243e1216f126b587a7c13e20bf13a4c831c417015f5b840087d64e1720c990f4f82c549ad64cfd0630834ec2d820cfb04038261c182e08972a41822442df26e730b988368cc2f259293d055656e11120c8b04c58f73c15160d8b0b7885b2c2e5608eb0415935ac3eb21e9f0fa287c2413e2085504e49d262e4b71e9b054585b2c2e5646d4be2dd908cf0a55c5bae419b16e70764c5b85ed87f6c15160d8b222dc5cac1316585b86cd8d4dad0b7092d24ac5216e9f36605b34cd8257ac0b76f9b233e5016e19de09bf040299eaadf37699b0bdf53e6e9336080506029326ce7360ccd25cd9720c8b354b9bb21a8257ae737088905e99966c1b4a1fa505c4830cc2c660b6f3aa685ebacb37799b22cdda66c19dd799bb4cd9593410dd699b8496990d2933752d504af85efc8335619ba1fc9a61283370c891be6935a43cba165d126d95c0c8ef20ac92e419bfa4ba720ceea54dd6d54c069729b868d9f26c1635629b84ad82d6cf9370a8b06c58322ce5994c9bb8558926ae937169d0446832445ea25a4d0b065626e3dba0bd3067187b8c2d7e087f0496907543c4a08d505fc85a943d4a1f9f0b8f905acd70a0bef04b790c6cc06a51850f9d50c6eeafa5948be8dc7b7413ba0bd30be987ffc2dea55ab04718338c15c616e30f71878cc12661737045b8293c3c9e1eaf0bef85afc19fe17ff051e828cc13fe0d692df587be43daa08d506028953c12de0c1d0452905acd70a1f9f0b8f93b5411760aa706d387f9c185a47330b4987b4c1ba63b6104a98294c1bfa0b2d2c5c836caf7d71e2d33c656fae114a73eab5f5c374cc53209d2b9f5c2fe411160c1d26d59f9ace156716b20f59eeac8bd6606ab2f5c5a4c1a0945eb863a85fd417d6081b054582e2c19160dcb3eaa507ae185a5b5536ea822ec198e1fe73e3587e7c81d63dcf239999ccc2f4e0d3b0f1385c9ce1d608012d0c821d412ea0b810f60961742d820b0d30999588c14a660eab875c5c543e2a60ebbbb58322281d70c890b7891dac2e2a1f153bb5d1cccce6657b919c851dae19120df10bf891cccce6617a7069d89f641492797935f08294cc2654d6b8b6882c545cee4cfd3a74834ec14a6797913ec525ae2cc216c0b8b5c33341afe5aa336ea505ae102a75aabf35c5a943d4a1f9f0b8f9c2acd70a096f2135833341afe1ff10b4898d4cef56081505f7509ae88d67c6b8ff89deac102a17093bd585b2c1b2a53b4a235deeacc0d609f112c08359414e2637506c2581ae2e123dcf06e582e2c1956081b21d55deae2e1240d50b6259eae3c5a7fb534665eeae2f96082b05458362c2e560beb04c590eaeb3d26fcd05c0576ae3c5a16912e91536aede7253ccbad5c2a64713d55ab8f6e82f4c3ffe722b0fa18230c19860ac30699878dc1a6e178f0427822bc3dbe08bf0fbf82ffc2dfe0d6905fc982ac529e09ef04528222cf1560d6304ad82d6c15160d8b06458272c3fd67784bc55c3334183a1e7f21119e08ae157095b39a682d6ac15709b92b158282c1b2a1f95339583074ec564b2ab395c5a94173e0a990fac8ec3c2cf14b2b8f3f96d549f1a67593f469c624adda08bb0bd387e9c18ce0da70ff3834ec2e760cbb0f738305c17f60d270573879ece5c6165505aa92b8aec571e2d0f3f558ae114a2ce8b315d68ac4c620995165b568ae3fd277cd05ca82362e4571fff23d987bfc1bfe0a370b1b8363c171e0b2f046f8337c167e177f05fc9bf2c100a424ab815c7b743d321699045e91f0c549a1e9ab7e5dc92cef954fcb845d82e1aef977f4b23e587894b8e547cb8fff822948cfa47950b3f83334cb9667cd3d059720c3ffe1eef0b689ebcce1e60a6eb2e5c200411121fff0f2a9decc19f60afb0b7d87bec1a76173b045d832ec18f60d870f9d8321cb9061eef0b6882cc42d220c91053787b642d821f7905508216419320d9f0fac9b2e4b1e609f10b95832ac18920a8b05c58322c1b965548bfa5c7ffc1aaa1755062a859fc114a17cd2b09832242fa61fff233e99f3418f60d3b067d87c1cb9061eef332585b44e1e60db305379520c3dca0be5064c8247c15921f590bf4834a419565f1105c58a1041b964fb2b325c7ffc3dde16d106d195334e1e61ed8b925c7ffc2cfe6c4b2125d9acc3ddd7c4b854c87d62b8971e210f225b12e114a080104ee87ffc2da217cd3e45827543caa17550f189decc19f60afb0b7d87bec13f60d3b0b9d822ec197616bb05438249c1a2e0d8704b38321c122e628b0f6c93a2c3d720be90f108236445a677030b9582a8414c20a8b0b7c8322c13460b810f3e879c41632091ea745c27742fa61fff0f118588c1b661e7d06d185be418b2505906cf58a2e13ba50730be95f22eb8e6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a57062482d3c182a7474b52bc364490ad4a578b72886eae4af0a990fac85cac11560a8b06c585aac3f560aeb056c95b32c8af0bdb3a5c87f6af0af0bd304b285fa4a0ad48578b4e8279412515057842a9ec44d86140578fed8362ca7f15f9786189089c10614f97846c87d64b72e174b06c587facb3f15b9786189f13410614b9785e99905c3c4a669704998293c11ee17f90b5287a943f3e171f378e9465cbe9a0b8106558976ca04d519786458262c7b9e0a8b06c5827c42d96082b27d989602cd2f0bf93b8b83334f78e08bb0f9d8289c12ce7097364b85bdc161e7c22b64bdd25c10ee4116ba4bc7b34d12e0dcf052f8257cde2e0b5eb44bdc2ac8cfa5846b84bc22bc117e17770f66879fc2f7e6f17a54c91ed4f6e977178f6e82f4cc62e08c3066185e3c2eee0d6304ad88a64e5cd6317844482f4ca22e0ba50bd28583c2d4a1ea5044f8207c8b9a6f1d05c082fc413327df0a88bd305c9c2e41178b5287a943f6e64730bdb5385ec42e7de724fd82a2c19161e9b05ed9cb9c7f827846b90bdedd4ceb24a98b10bdf79c93f60a8b06459cb9cd9cd4c178b7b82c3caed27c22b20bd039c199a68170bfc9db9ad02f08892ff382ac42d621f890bc78293c8a715fe7b3f39c064dbcd4fe78f92909d4806a7654b3f3c7b7417a608c3066185ddc1ac6095b05458322c114a72e6bef3ce0ec79d249fab6f3d3b9c3f2a1f2530f382f3416bd45e7864585e2c15161f8b05f58256c2f365018b0f3ddb9ce34e6ee6bf73c30bc145a162eb773c7f34752d4ee7ab739db9e179a0976ab73c2f343f9a0b5f2a738a8846fa22e2116cd5cb9e16b61f5b06c587e2c139608cb26735b39ec49a1762a673c5c24bace1f08aa73d27ec15160c8b0be582f6c707659fb04df5c39e8b9a67712c4c82e0281cf5cfb23b39ae9abecf09670ff3973629ecf1edd045e975543e062120a3b3c222417a60da50bd28583c14be0adf06ef821dc2ff27566aeb3c30c4106209c11b255d59ee0ce095f0f6682d7ccf1a08bb0ff382294bbf26867263387fd42fea2b653e3387b743da674e90ff18280c117a0afd046c87cac2d261e8b040f879ac13097c6786698ed8412fa7554a633c2fac10360c1b054582e2c3f160c8b34095a19e1ba647a704e95c19e191208a537d3822ecb78d7fa7840085884b8956fa784b387f9cadd24a9906e991e9ed7327ba78f2996e9e14a660f4b5d3db69c161e178f052782adc2ff208a53e115769e3d9a4554b6d3c2294a54d4da786e38219c5ec20add064485f4cebaa2e91040593222e34f08890f669115470626e95249c8b35c18620a8918c087b249a4609090b5082e0416a27e190b4554a9e3dba0bd32493878cc2d7e17dd051e820cc146608f70bfc9c2ac1afe74b5043f87b3493f60a8b064585f2c2cb6632705c09409c8a4e1ecb04e58358c3d160d8b052d85d2cd1ea0c22b193c222456ca2231199887fd416521feb06248362cf1514527a8139eba4139634d11f685249e3dba0bd332138230c198608bf0bbb85fe4b44e17bf3de3822ec3cfe09672c5a5689e3d9a0d6305ad9f8241b162b6520845089e17826454be13c5f2c10560a8b06c585cacf17154278f6691e52c84f0bf933e35109e11120c490b088c60417a216cd05a85409e11121f090b8485a841b425a2d0fac87b24e08e08aab3e3d311c2cee4bc6bde3c3224b78f16fb04339bbe2978f467d2e4187b74176e62c70b82973d4b7761fb7058a9bc74a38e17091ee78372c17020b8b065599c62a38f16f1276383684b45a1f590538885da9d8f0b8106459b364151608bb0b958591c198e1f590682832642f8962c784008322413ba17b721a387b04d9b21693045d87cec154e0da70ff38ed842d820dd30f69837f412ee1f1d2b769c6243da25f850f5685e9c11e20b2d069d82b2416da176d040391e0a868f7947064582a2c2d961f090438825dc3e3a16932fc25e51e3dba725b05c085fc42e121ecb06e5908b43d160b8b1317836dc12560cab040d82b9411b21f59385c824642f421fb7057e82c5417ea0dd529c0879da988f70ab233e9611cec9a588d3c23d201cc08d58478b669201cb9066046b823c362c2e960bd0b023c22243dba0bd3264385b2c3d9609cb06e582a2c3d160d8b05c58322c3c960d2b0f4d8596c2c96092b052d85d2c15d60cab385c823643eb26d073343830041b8234850ff487e6417a20d0305a88258c11520c232b43c29cc10a966878f6e82f4c845a0b81048c82e643d421f7d05e88258c2e2216a30f799e682990f1edd0f8485c24f60e0c8b0b458262c15161e8b06c5878ac2e560b2b0415823643eb245070be0836844f9e5d2d30215ec1e8daa172b045582a2c1b1617cb0ba59141cb40e09713add5b41e11120da105c083704c1aa0bd0a283c22243e121709290382a2c191646d50f95822ac3d160d8b056585d2cb40e0c4905b882ca413820bd0ad03c22243d920c711b2582f42a40f088906a58332c2e5646d5046c87d642d1617c106d087a2c16e2094b054495f82900f08892e7a92eecd7f61f090b84829c43ce25a2d05c08bf0419160b290b9482a2cb3416bfb8b658372c15160b8b0645832acee317dfb8400829041a82163f33c6957ee11760bbb05138238495f559fbab34924e494a949fb84448352c2d960c31041887c242e121ec904e085a8416522fc0b37dc2a4c11264cf8bd7dc5b343ca237d1041852bee100209dd061a828d42c1a0c3ebe7dd70d4add95cfb840082774158216e90f74827a41bd216f706e7822bc3d5e0c4104a0826dc2ff208a52f5d985ec2caa0b55233e92decb9064bbb0fa787fe4169d4b7b8667977c49af61f4f319e821c42c5e6bcd0622535ee137275e12b5d858bc2d9e1e5d04e895bb4b1e617a70b788e682c2f7467d223d9c9ecb9ea5c832ddd87d3c2d9e0b1506ea87b1c1a7609872c548a29ae4f70ccf3890931ec3e9e633d04389faec18894c7b864a9d75411760b472890511ee18aa55bb0667973d497760b4f04f28ba4411760cc72ddd85b3c2f8a16f10b848f73c1b96) (ReplayFast.packedGroup 6 0x78ef84a1830fab1df70ef04185a3be145a25c705065c3be6a2e0c51237a583be13ba17d30b618270c3f7e0a2d363e5ddbe8f660cf6abb7c78dc2e6e5394a3b7d85d476c17b6f86f287c4c61a20d170b8b834ec11760ca706d38ed84165a6174a6b7c2f6c3fb6645705458362c88b60d6eacb7c27742fa609e306f182f8c2d5e0abf3b37831fc12864e6f84f69f46aecdf0c892157941bc104e0a27069d822ec2ef60cfb05d3859ec10ce746f339782b243daa4008ba37c200419120a49315787984ac660d310f6a858a42db9506f844595ebcf15e5daf15809d4a411760da72f1755ebe19126daf04d482ea415ba08670633822ec19761fe70f3d87cc4bb5f08d50f695b6be10020c890564833ec15f616fb069d85cec11761fbb063d85e9c3ef61f3b056e85b74d55e178105b087984ac66160d069883014e95d6aaf8400830242d821f6d128d58abea49a0c08a157d22bc3daa1655046a912bca95d74af844685e42a95f572920a482f9a895f57293c57c7f9c117608672194522be1912572f049d834ec18f61ea704588a66c2c52082906d655cbe1116752eb397c2004104e0c270513834ec2e7608bb04d3859ec3e6208b13bc185c841a420bacba97cac0411760a2706d3934cc14aa512f31949d4a4bc5d512f8f98820049ad21e4d3d9b578be193a68a8b717c7e0c15a54e2f84ee824ec157649e9069d85aec104e0b67254c824343c1a0ab505c1879f2f85f0d3b065d8599c2c4e5c7cba17c32d49499542fb417990be13da088ea217c22ec10ce2c80ac17da6dc3db9682fa35b9ff3a905f0815054c821542eca0965147f5ff3e11164fcf04f68257a9f9f57f7066696f3c13da17bea3e7ca53c180a42b6ade7c27b413ba6ccf050193b3c3d32629b0fac85cac11560a8b06c5826fc2d560bdb057599d64cf1a418f0f3e822ec3d3e0aa706d385a94fa7242cea767c277419de6ff70f3b9ef1ceb9a08bb33ac82a9c1b4e1e7d043690b3e165a0c930f8e985d2d99f08010f6e82774909e41b7045e823643eb21e9b04cd85e6c17d20a8b0f4587e2c1a9616cb04758346c18b6095b04a585e2cb49e0cef37fb879dcf78e16cd3ae69b41c117667593fda95bb43c121ebb0ff385e9c10e217c1069d82e04182e0897055087a84133216c105e887a7c14220ca10fda9823c3cf95a4f85e99008ce0560dc104379913c989e0bd1061185ee4ad0d4c4f8f3b83014bb5609beb227c7ffc12c60aa3043c82f441399484f84be93e3c11b20a190b0f87a94f78e08bb26ec53e3e3ffe172b0f95822ac19560a8b0f458362c171617cb0635825ac2cb60bdb0f3585d2c15d60b1b05ad8372cce1e6a8f0f3b8ffb43f8609bf043783014bb55418f85e982a64102a08553d4782cccef120ca31b848258af51f3e010fb298582d51f09dd3ae69ef1cadda6759045d85e9c3cfa1fe7069d8305c112e608f0f4f82a64102a7257042a825943f86363eb047c5f4c2d4a1e531db08274cc7d21f150b2e8f542ce1f09dd05e985f4c19de6ff70f3b9ef1c2d9a75cd045d95bb4ceb217a70fd3879f41a76173b060b82c5ce41e09630b5187bcc19e608f3042a836cc153a5a0f0f4f85a94162a1e53062c8dbecf8915a0fbb5c9fae417e27636b907c7b7417a617d305e185f0c16fa1fc30599821bc11e61ff906d982a741bca3b1727fb8587c3d3e7dc9042a83594fd727498b7fbc201484f94ff78b5282c54f1c957f7844482f4c13da17bf21589d5dc9e9a4f7721fc821bcb5ee172b0455832ac15160d8b05c585f2c3d360bdb057582d6c1b963fc10bb18aa0480b60b330f3b87bcc18620831042a82f24e9327cf537b856bde3dba08d90fac942e4690a0be90fbe828643d3e0b810fb1986142c3e169906d082d6c15ca0cef06c587fe4162a09cb13a98782410e216930f2253dde3dba0bd320db822f411b21f590f4d82a2c11d6095b0fb185d8cb72e1e77202d898d43f725686babbc7b741bba4c770bb1955a412b60d5b05ad98a6cc3360a8b0f458362c19de086f069587a6c125608ab0ffc823643eb270b9316a902dc3d3e1e7730c28587c162a0ae538aa531de11121edd05e98340c3e460b230fac85cac11560cab05458362c17160c8b0be587dac3d360aeb05ad8372cb20a1f6305399016c10aa1e770618820c411520d1520709d262db6f1edd068187c0c1732556924b4837d410420b80b4dbc322caad2744105458340c7c4141b78f6e85cac11560a8b06c587a6c16b6249b045e51ade13da087ebd5bc78241b0a09f106b289602e56f1e7105c254ade13320bf137b450adecc56166ebe5bc7a942d4a0d1f396a82e7ae96f088b0fe69a2dac96f0ae5225bcc244c51978b7b85c9dc643fdd68b7bde397ad411760a2704b39f76a816f41990f6e5fcde100209dd0f5a826d43cfa16c10f689b4a28e6f1f0507025ecde4a362a84ad9bcff0416a16b378fac96e5c11b17337844598aec972d6337a31b97f5c3dba7afb0418831442ca246f53b1b82a2c12b61763305485c8c2fb60c3b045e87a2c3f16685504a5830ac886d763786458792c2f964436a31bc782c707674193d7d82f6c2fb60c3b054587a2c3f160d4b04a5830ac10620c510b28910de884e0b80bc1bc3494f7ad58378fca9ab5c70760bdb0fed82a2c1b16098b33eb57f5e1a9608cb054587e2c3eb66ce6b3ebc352c17d64ed6bdebc7b74cd1a4455374a93b5c17d617eb0ff58306c92d20a8b0f458362c3f160d2b0f4d824ac16b60aab0fb197b5c1bba1f7d0bac87a843f315ed78f6e9dcc4bbd14ed78ffa97e5c2fe956d785e990ac4ec9a0b33210693832d5af08890f448257cbbf27757306b82a2c19164f9729ab822ac15560d8b0fc585d2c18360c3105e087fd2e1af08eb3e4d82baac1af0a4b06a585cac17d60c312cf485c42eeaf710129ab8322c1516172b05f5823642fea081927b354d5e9f2e0b81045582aac1b161f8b0ba58306cc4115557901891e548562420d27068e0ead2af088904b285fa411b25f110455831241b160915187a5395e7e360aeabb2bc22242d92))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad104688896bdb031fff06cf935bcd97d8d818fe498063eb030d9d0fb897463ab03729b04e695933cb0316cb06e582a2c17160c8b0f4d9f4b3b3030bd305d982ccc3ffe16c934ab829bc3c460d9104c664606133a1f72f0c0c5f2ca132082ae0c0d2e7c17018181c740959d4114aae81066a82fe58d01ae8185fc9cdfd0e018e81860b8585c1a7608bb041387cec12ce5c7ce340c22943ffe87010f5285a94123e0d9f72409b2e56502f281b22b8e0eb6503088922e69cf6c11560cab0ff88362c17160aeb06e587825d9031e71053882e0418920999060a9f7c4110a0854f240c84dc18861e9b04cd8366c2f360a8b0f458362c3f1616cb0b95823ac1ad6082b0fed85e2c70768f010f0482fc413e27c191420bbc061ab2af0186b287d1410a98f018444879c414e20b8106248266489a20c8506ac61c069c5e6f75045d859ec2df60dc70b0bba804ba7ed300f980d57341532342ee980c7ffccdfefc0105bb9ecf53a0183018400820943f8a0d610f2c6740610021fff65008367ddc02fe015700832d43e260c9314b38274c95320d430b338799c1ace0d3b0b9d832ec104e0b0704638791c2c1a0d05041287f1416c21e58ff00c32242caa17151fe49ac63dc0316935700c374c3da64a9905a18254c2cce0d6714b3834ec19761ea70b5382cb4196a099d0f567a80617ce7c2f040b728063ffed2012fc49dba54401d2018fff82014180aa2018f77829bce1ae482efe00dacfca3de5c7d05a18350c2cce1e6706b3834ec2e760cbb0f5382f9c3ef60b0704638791c2d4e742f040082f4c3ffe0b2d065a8583410ea1f750b6087b04b3fe1ed30b49983d4123e0d0504799b7d416660b6536ff825143e2a4cbf0fe28302419321e59069487d641372409eb6ffc7ffc1b3e0a0939ed932fc11561fe5147a567fe3ffe0cd305d687ab410e20cf104ce8247c52ce0d9f0ff89cf6c7cee1e08b37fc22243dba1fff06ca85e54707653a105ed85f6c3fb6083b054587a2c1b160b8b052585b2c2e560dab04a58262c1b3609ab1a9b9c2e43dde16d90fac823641b3e40b7048f8b36c16ee425f3f779b41c2cc6487eb9bfc22243dba1fff04ea8795419aa16d527179bdd4117616fb070382e1c2c2e77b305bb82294ba7e425f27df836542f2a383b3f7794e8417b617db0fed820ec2cc60a8b0f458362c17160a4b0b6585cac1b56094b04c58366c13561f59046c8d4dcda0e16d9243fc78242f820b8105cc87a84117a0bd1171f89dda9f7f0801064485f4c3ffe6b3f28f7971f4168616670f338359c1a76173b065d87a9c17ce1f7b05838231c3c8e16a7065a8583410ea0b750fba82cb42d821ec13d9f932fc19a60bad0f5687f2419e2099d05b48247c1b6629670b549b7d4b6520d9f0f779c35cd97f482f392b532fe3ffe1ed30b498247c1a0a082506cf87fc48b9a73db05c085cac19560999054582e2c18960dcb0fd08782414e26f70bd9fc322415520c08b59fc209c2c4e0d3b065d8599c102e4a99297c574fe3f0651ef04138589c1a760cbb0b338205ca5f1593fa09f9f97c11ae1e0f0b2f82fe4ac7d413f84e7878bc11164e5f3df7833549c99563f864485f4c114a7e5f0664831942cca1edf0bef8222cf87d423f8f319f032f87f6bdf2fef93dd495321667069d85e9cc6bd443f86e58782417e209f105c08312418320d65042a82d143d095fdf849d82aec1a7616bb041382d9c9532090d0b5a91e32d7bf09dd066a85b549c5e6f75045d82e1c10ce42df0fc1884dc3d360a8b0b65947bc104e0c270b13834ec2e760cbb06538599c134e081706e98274c3e3a0cb50649821b43cfa0b2d0f29826b4193e08712d5a50b7ec6be5c7d254c8209c184e1627069d85cec19760ca704d38205c1ba609d304ee87c74196a0c930436879f4165a178304c18794c135a08f9064f821c4cfde1ff11c7b87822c6bf08010b338359c1a760cbb041387a9c2d4e1f1d065a821b4d8be160d059687e343eea09ad37849917afcbf088b272f9b97e19aa5b1ea72fc32242fa672170f0e85b742f4e0867069d822ec127616670513971f284bf16cd319b5f17e2d9a49eeae2fc7c74c1dd6c5f8fae827542eb9745f8b6594bbc1395645f8f8e832d4151a0927069382c9c1a76173b045d8329c2cce0c2706d3976d41219779f8f8e832d41519679f86669627a8f3f16cd361a5ee7e100261333fd385b02973f0889054487e44ae3d639fbe8d859da873f0bd305f58d56c3fd56d9f84a18257a9b3f72ef06eb5d67e17b617db0fed82a2c3d160d8b0b9582cac1b3608d90fac894dcfc3e1f98af4fc5fe47da16e9f84a1821fa9d3f172b0f95832ac15161e8b05c58322c2f96096b0f358372cf56e52b73bdc5f27e2c42496aae4fc3224182e0917069d85aec2f4e09fb17f55e27e14420b90ac4fd3e342d1d689f85c085c443d420bd0a84fc20643fd25e98a04fc5cac11560a8b06c587dac15d64388ab8fc5c4417a1671f845d977d28e3f1709387c87c22b63f6f75045d98b32963f0cd5398fcf604c59a09fb045d85aec12ce56e92fb39d47e122e42f8aa8fc35a4ca3f6cd9045d87cec144e0967301a988e2e23f0c930b1082eb2c23f56e9217c97d9afc3f1edd0bd082e641bea0afd045e5587e9dde08a504a1826e4f9de095b06ad82d6c3eb60a8b0f458362c3f160d2b0495822ac11966e4cb20fc2294128609ed2c0fd319c93f61ff505458ad9419165356a00fc5a843c117fef844483124f9ea1710a7f7c27b4c7dd77ef864485becb3dd67ef8bb785bbcf7df62cd33c656fbe128609ed30f752fbe3f7e0a2d04bf54fbebbde0b7eb1f7d24e48bce4fe738d3577be1912088b0f6982f9c3fce0d3b045d833ecb3df086731668ee0293df08a52c465c7be2e761e66a8f7c3734c99961efaaab9179cf06d7eef8b058782c3f2a56d6a777c7b7417a6093d04618330c532e09eead77c7a6c15160d4b2c775cbbe1286576ea977c2a2c1b160b5b36735f3be3dba704d05e95b3be84325328a677c277419264b1905d6593be8f661f76a277d1ecc18ed) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x173b05fd85a1d47c2764d487098a6ce1ae16cf4470836cc1766846105a799b8c6076172b059982a2c19461e150b5587eac12c608551b849dc243f86702ad1f0c222419121f4f5a3082b242d92f9e142f085b3cd972f1c171708312413e21e0904389295cecae0ccec2f0c2c54464df9e18f4d8266c2f360a8b0f4587e2c14960d4b0b6585cac1296178b0fac82364da0e1e09043885f0494ae689f0bf48333b5dc309b77db0858bc9a1a9ce15e7087d3c867616cf365c9915de382e58170b0ba584e092d66104e983154c4520c0d0fbc83344f265e2e18b658372c15160b8b06459f4b379c31fff394d9172339c31f83109b8274c1ba61e9b04cd8366c17361e93054587a2c1b160b8b0b6585cac11d60d6b041587f6c14d6a560c470c294c3e2a1fc4d870c20ac616230b6c870c2a64685eaf610fac9915de382629b0b9582a2c2d56418ed7b0c7e0c426e09d30f4d82e6c3d260a8b05c585cac11d60a6b6a307ed862fa6d1610fc1884dc13a60dd30f4d8266c17361e93054587a2c1716172b0475835ac14d6e5610fa7950a4c7d20c17305e834ec162a17a706a9bdb042db9e561dcb085f4b4ac317d32686ba5843e9eb961ea3085b3c14a6cc60f4b0d50a486760d530b67b8584b93ed660e8b0e8705c4c21f4ef0b0c22242d92169d0548831242dba09f1060a87e9c3c1208550b9d821c43cca7488eb30c322417a617d338248799418aa08550fbc823e4142a0cd1059982b2417660cfb06d9834ec3fe6690cf130c5f4c2da25d3b058a83254112a08097a3096f54d9decc618f8991ccc1b65f461a35695bb368c308952c5475186153208150562835648e6e0854c230c37943c460ab8dc30e80853e420ccd26d3822ec3e760bbb0b838331c12ce1fe76350bfe841bae52d50b4b7fe875382088f0bdf879dc114a9ba10f318e0ec17b61fdb05458362c2e56098b06cd8d4dc19de6ff70b6897d6b3743cba13114bb0853d81cba1cb50822241912d6a1661091cccce6690210bd38319c1a760cbb067d8789c2e4e1ee70f3d82c34e1660cef25ae9c35c71eedea10f4f9c3ac1baa1e65042a85855c34230b7062485b24159227d904d4879743e99e1a1a011943e43d8216c90670958cc4fb1dea18ff882054905e0a990f049f7c410aa088530b075a868e66d020cb50e9a84aa66d020d350c36358381c6a186e885b3553820dd7044785efc137e56ed0bd3834ec182e08a53e5abb084e66e7fcf1c1d9316df94308890f6e836542f2a1e631c1d94e8417b617db0fed82a2c3d160d8b052585b2c2e56094b04c58366c3eb208d97f909b41c3c1217c105c087a8417320bd1045e87b241032689eff90c2224156216b10f0467c872442a5c15f106bc86114a42b10f04820c42d9609cb05458362c3c961e9b05ed82d6c426ecec12d9b66c86145a675926d392a6411765f672b748277419261f1d065a879f4170668eefe90e3c04b569bd218f7691c7bba4308892158830c41062420d27068e0ed524221370f4d8366c15160d8b052585b2c10567fef18c087b24c8e9a92184449b134b05e6b370b9587cac19560a8b0f4582e2c2c960dcb79206f8861bae088f0bdf879dc114a09bf2158947d4841a4e0d1c1d9bb9cadda4da733ac85e9c11760d3b05dd87f9c182e7cb568109a0bce66db22184ee99bec2fa59221a96a8375c111e17bf0452936ad38420c2d239967087704209bef610c259c3fced020e610c32243d8e17c72624834ec2d760cfb053385b7415ba0c9d246c6e086f7d61e2d33ac822ec3fced0212c17a0084f8b60ceee810c7e0ca5f1902184b387f9ca5f1a0218b7aa6f057f818021f3e0ad103ff83dbc1046c6ff069b3ed3c0efe0c277417ce17e7069d85cec194e166704d382cb50b821e7cf3e0ce0ec17b61fdb05458362c2e56585aede0db6dceb3d9bc1866687b349b4e08bb06d38259dc782d3c184f68250ce66de3c18beb85a5cf04643392b769f16c2f4e1fa736518319b5b831f5706e78297d4b82095f36cfa570613da7336f2e0c28b4e7f1a5c18fe6b67038b83711f0f3e6170619260bacfce0dc39cd7f64174ece0d369d338308bb04b3aa706bece56e9239990be3e38308eb057582a2c1b160c8b3e1d68706b05eb440e0e0c7ffc139a7c5b394d833bbbd831ecd320f67b06a85e7336f760c3605b582082ee760c5b2ce52a745efb60c5f4c113a0c9d2e4f836cbcd8317f9319b96bbc692d86c1a00f82d43f5830909116ba1903b5831edd0fff85da43ed208e9067482ba4172e1f97057b87bdc139e17cf0f17834bc2e5e1f2f055785abc12021f01041e8222c1286c4c0ea60c35c4122594c18444830c453023776e260c2fe551821f951c1d82f6c1516172b2c6a6a307b2827f5545a082294b1aa172b0f95822ac19560a8b0f458362c17161e4b0be587eac17b6164b0ba582bac16b60dcb286a87b34186208310bb1924341a9e1ff90ba788f24530254b53ff762d07d2821eb746a083334145e0c1d26d39e08cadda5ecd33ac822ecf8b617a70fd39728c18cd8d418452963543e560aab0f4587e2c13d60c1b04f687fd4d78608b4eca0c35a43d6ee9418f66827b4111208a50fac88b4c2e561f2b0455832ac15161e8b06c582e2c2f96164b0ba582bac16b60dcb2f4f830c4921a1ec93ff7799062c461eb8d320d65bc19edc64185e682dfb0c830889055885ac4bb4e0ab6cd20c7ffd44820b770f6682295c481f241bff782a243d92401f3b1b7890613da5556d120c37449cddc241a0c7ad10304832ac120db9c0ac1105dc4185e9821543c2a0b3304118258c7c7e2ac0da20c2f4cf59a70d70fb185d8c45021f2374208aa0414e641b71a3e7a10617a60b33202b93463108309d5066a87ffdbf020bbf6020939bc16edc0418f668e0c49fddff8186d9afe06133a7b6eefc0c35a4c59a3d81045d833ec13f60aa706d3834ec2d7617a7048bb6e04137e09773ae696fbbb703f381059685f4c3e3a6c5f29f491dbbe703085d0f8e85d73a7031fff40c0859fbc70374b704ea9b97b87030801064487cc41162) (ReplayFast.packedGroup 6 0xa530b7895ba4117616fb060382c9c152e0ac906ae8302c18d20d2304308293412c616c105e182485caa1fc71864485f4c3ffea7b13146822ec2df6088705c38371c2c2e1717054bb81c418aa16e5057287b9589620ac90537836cc3dde08f3052983574c536be510605781c619120bd30be987ffc896e0b150f8a85c543dde0db3056498a6c1766089305ce8c345a2a23b16d3d8c200412aa1f552b3a85c2c182e0a170b0b834ec2e7608bb04138231c12ce4a995ed885984c2660a0d055a8a59b7b63080104ee85b0582a2092105498b46c1419f5b1840087ffc1b3e645778e09b2e542a209b978588247d8d6209550faa959d4182e0a170b0b834ec2e7608bb06dd8251c104e0d870b238259c160a4a994758823859d630a616b5863ac6100216210f1083113ad63080104ee8598410c2548ce358eeac42c2e08bb6a286eac7d56208bb04b3b0943d5630c890be987ffc2df6088705c38371c2e2ec4b10ff283154192a089506d982b2411260b9d0b648c34451fe0a6f04cc836647a5e47c30f089ac8389630c890be9837542dca0ae50f7282b243db20db304e89a8a3e16345cd39ed85cac3e5608ab065582a2c3d160d8b05c585aac2c960bab0ba58372c2db278576dc896ad3ae631f3b055d822ec2d76161705b3959d49532e490ed98c22243ffe16a50f528367c123e645778e09b2e4e7b60cab05c587fc41b961e097e18829c48ed19d318b5287a94f16dad31864487ffc2c9216c906ceb6f45fba2f43106cfa13441b9a645778e0a44c4acea0c170b0b834ec1176082704b392a641419913184449b2e418920c1504f8bf0c53c620d3b7118678c62fa61fff04138249c3d4e0be7050692a641a860967045d8585d9462b6510f69a3344123e0c536cc0836cb94630bd30fff85a4cc1ea091f047997fa3c4631667060b92a64d67e0a0cfe18c2f4c3ffe1ea5048f9cf6c7c020b330bc99dae3e863096905e699e34ff6a08bb05dd8369c12ce1fe75de88222c2dba17a70fd38319c1a76173b065d833ec2e4e1ee7060b82fec1a4e0ae70f3dbef45afa24d130b2a82d5411aaf7d1840283014a9c5d7d1bd9eb0e042caa0b55046a83014a2c5fbd1be5aa7b0377a34a99347776f46100209dd0fff878d4167e096905e68222c1912678d1708822ec10520da704d67f747f5a2f9d10b52a134412d273370445ae1842caae5d1045db8b44f7dde5d184ee87f9ce9d27d0504e97e74793a20969051699e34111616a53d3a727461b9ad3810b52a0744c06a1f3b24f4822ec2c2e5674c0e8c32242f4686d10faa82f9413ca0a292b74822ec164e16e70b0b82634d67e092305a1828330da3086d5c687eb462d4a09530f298294c9aea60f510b6a0b447b02088b399ba8b45c5a309ed377368b46cf1a08bb2bdc60b4709a29cd1069d8373519a19cd184ee85f4c2cce0c173f3a63346104e1ea7050687ab495320b2d06b3832ec2d4d84d18fffa6904177db8d1d3a8a2345baa2a3510b0b82554f4e988d18be985a4c3e26c0d104aa87c54577656e8e068c20054aa2567541489acfcadd20a0d045d92a642ff61e677ac085cec2d8208c7309969d46191209d50fe495ba411761617359f828349532166706b3834ec19761ea70b5382cb48631a351eea88305d1aa20d3b0f53b1943baa356750f699acfc9aea0d43050663546182ea551069d87a9d6ca195518b1082bc3caa30a210b466954610020c17050b8585c1a76173b045db5944118e16470630829841a0a1624e8a8c29bc1786303b12d8685463ffea650e0a8c36ec128e7fa704706f94617a61fff06918368c12c61eef04118c0ec1665b651847898063aca30dbb06fdbd60411c1a651f6c087bbb8ca38d8106446194615169f90fd28e29443f9a088b6928822ec12cefd915d4862947c4a20ccd0445a4943a4a362cd366c64946963edc50f128d0ac4a3eadd20e128c7a94beceb2212b746f1463cc66c5aee28db36411761f3b05138259c3fce4a994a28988e3a8a316932fb3651468f6acd910577827742fa64733339985e9c1a76a9c1052abba443fe2f3010f4982b4c3e260c9306d9879f42cba1ea332a46fe46117609677ec867e461b16174b3b1b6be46111216cb0b95823ac3c1273db04f882fc418867c192f88835655e020c48edc8c222414e21e7160c0831239723084f0457822fc3cfe593f49c8defbc11761f3b05138259ccf69fd91866a8f604bece56e904fd85aecea3dcd91a58f8200413ba5eb5366c91ccc11766733051382a9c1b4e09670bd3834ec3c4e172705869fcdc141a166105ba85dd42d820b2d62e07064611d60aeb05458362c19161e9b3f9c7ba462d4a4a9904cf91ed4fcbdf69184448361414e21e7106248bf043f961e8b06b594adb75236bf506bf76a46ff6a67593df792a64ce3dca918f6ebc244167a173d0b9bb22454b82087ed148d7d9cc53256e8c148c27742fa6093b055d927a41a7616bb0f298294c17ce0b670f3e960641b65e491849d87cec157649e9069d822ec2d760be70b0b82d9cc5f1c8918b7a9ba7d2b81f0918f6ea3445ca220bd50bea87f5415ae0d0f0fe78317c2e7e0d01044087f742c7a8f1185fcaf44414ee0a3f0f169efacceb208bb06d3a6c43f6230a8b05f5827b417e99b11ab7697b34f04617a70fd38319c1a76173b065d8305c17f60d270573879ec9a25bd1186e8828fd3642083f36dc8250cd1698d118bb487b3c2f9eeec14d90828bbca230bf95288c200413baadc15f08830d4146a16d754887a446a17a58bcd488e4444e66e163f05e6827b4bc667dfac888c7e0c5a2e4da7045d8289c141a78eedf08c200413bab8610b7487ba413d20de90bcb85bdc115e0c4104a085ef4664efa10c308c250cfdcdfa11a6d3822ec177608fb05a38331c144e0de70ff3a4845a7820c2ec908c5bd4191208a55c088e0ec17b61fdb05458362c2e56098b06cd884dc6a6e64570fa785b3c162a85e10be282ea413527bf4dc08ebb841ba27c5f0470ac0443f06090d065a858bb60230bd30be991ccc2c5e4d0d2f6695bb43f4e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ea7466885a9c2d260b2d4aa8826b31953a4a92de685e9c1a761667254cb42a34953442f4254712a778a2fca0c254c200416f60aa706d397d9c165a1f1d0649832d4135a16212311742a6b79a0867045d993e341531e5304a9879646375ff298fe692c7dbe5399c13de367ca714a2731f355a6bca61ab2172b0545825ac3f9a4b1f05179efbcceb208bb2b7497d9c3d267cfb056787fc4ded1ab298fff834bc19be0d3f4294836542f2a383b29d082f6c3fb60a8b06c585cac13160d9b0fffb5cc4426e6035046c87d646a6e0b772dcbb14a684befca0c294c7ffdae62603505bb859fdc4a20dcd6a1487f942caa1e554a04b04a41b3ed14962e4704a63ffe0b150f8a85c55b8521eef0444832243f062137063187a6c13360d9b054587a2c1b160d4b0475821ac10561eab042aa08a4add208bb0b7d82b242d920c49052882f4481720978c114c200412a61e535264770a6104e1627069d832ec2cce0817254c9c3a539a1d429c364b7725505208270b13834ec19761667060b8205c95326bead414fd3243f060c0d040692a6416860d4371188799c12ce0d67069d85cec11760cbb04938339c17ce0b0704638325c2df616170f23b6f2412a60cd314b38267519a1dbc98400a26243da616c10510acf24cbd68300d9e4c32242fa61ff91c688263412e60db306d1b2a241815ddc98fff8367da292c5c9322bbc704d972a15104dc87fe5e162884905377172610021f83109bb92043d36099b06cd82e6c2f360a8b0f458362c17161f8b06a585cac11d6094b06b5820ac14d6178b0702b1b243d2609d305f3834ec2ccee9710b60859859091c6c9ea30bf5230d931fff6d64aeb261b9a167eed64c7ffdb192b2c9301a82dddc4a292c90b3f6cb263e762efb414864b2759921f837a648209c2c4e0d3b065d8599c182e081735f56b326d12e94090baaabe23e993080146848254c3ca60a535264d83d4196a0dd305069f27dbf81d8c98fff8367dae62603505bbb89442cfe1fff52a487e0c426ee4810f4d8266c1b360b9b0bcd8247c15161e8b06c582e2c3f160d4b04758252c1ad6082b053585e2c1c0aed4949a487bbce5320a99040a827c4c2c208550bb28a103269309b97ea487a4cadd24fcb63247f526a56e0b812213a752613e24118f6a4c209c2c4e0d3b065d8599c182e081704e9ac8841ba5a5498fff9915de3826cb950a8bd6c41372175578588247d10920a6f70a4b4526104e3deb359f785275c92ba49050b8585c2e7608bb06c38259c9532b970d724d5ba411760b87632483034101ae231069d82f9c71cdc64984e9ae5c4d1d20be6dd24c2005c49216c10490bc925d2e2f4890b337c926101a0cd37118834ed82a1e249840085f4c2cc20a610430b2124181a4a990669b88c43cce0d67069d85cec19760947068b8361c3c8ed4890b7c82c141b460a4506d9822e52301c849865a828331093ff89060087fa43c2208d9359085cac11560c1543287fe26d2423d2f0f4a83054142a37aed7c4c7ffc128a8609359fac3c4117616fb07038221c3d0e0b870b8b82a5d491209b948c48247dcb120a6f04b285fa411b2172b0f9582a2c3d1616ab063582eac3cd60cdb0b6c95d24fc527b1135c287a143f861f2d048979626100217d3474485b0414c208610b7c8368c1b66898904a9afe0313138d09309992a64e3de08c6c8c4c20042fa6f289474485b0414c208610b7c8368c1b6608930f11a46031d130801064485f4c12420a210f1087ae43c46162306d98a59c1b468d0906058203595130d5d569882b23e51308010be987b65a91216c10490b322572e28d090b338294c1a760db30449b05439913080d7118bd2261a76169360a87522610020a61043087de34913088905e987ffc3dde09d958709c35cc5368509048fbec2414de303b337185cac3e5608ab054587a2c1b161fab0f4d82eac2e96dc410f4a85d943eca0c4905998294419460bd104bc830e412c5fb098be9bac2412a60a537fc07ac2610028d0906068203495320d4371188799c1a76173b04a382c1c118e7b9f4180984cc3f0a16c10510832e31a13080104e982f9c1a761f470b33984cdd2e216c0c284c200419120bd30be987ffcdbeab6f105b4834a43d52284106b2829c410aa1e15059982ecc1b660a5306058348d7ca20963053782f0c2f660ab905f4878842f0a16c10550964630c131fff060b8285c2c2e1e17048b834ec2e7608bb065d85aec150e082705838361c118e164704b398a34190e09fb068292a64123eb97136fab0645c30289f0ca04c7ffdeb6209457e388247cdbeac19170c0a2bc412aa1f552b3a85c2c182e0a170b0b8785c122e0d3b0b9d822ec197616bb05438209c2ece0b0704638591c12ce0c8704fd83414953289f104dcbb7c414de09650bf4823642e561f2b054587a2c2d560c6b05d5879ac19b616d92ba49f8a4f6221e8504c287f0da981edf18400827758be26c833099831642d821e7d051087885cc81c5f184008234c52ce0ab50b1182834180616610b8c85b0313e30801064487ffc3dde09d91c7b98a6d6de20ac906948a10414e21e090b7885f14104a0a610f29879636de3088905e987ffc2d920c490b0a8215412ca0b65053782ccc1b220ca3232485ae315e3e2f10b0b822ecadd27ba72fb378bc6191217d30fff9acfd61e208bb0b7d8221c3d0e0dc74c7887f9418aa0b150f8a85c5410aa09d906d982b2412ca0a6f0f1198c2331e31fff06eab43c43cca1eef60b88215361e309675148743c610020c890be9821ec2df60c07044382e1c158e0dc7059382a5d96e209e505f2828a43c521ed906d98294c83760da3053082be4181616c10626824841519cb718400832242fa60ac904e8b35c4181a4a990f3385cec160e6e730bf282dcc2ee6789f04c6735c62fa6b9710b338799c1a76173b05f382c1c1ba66e7306b985f9372e3080174b8b3ac42d81e97184008277412421621050682dd42eea1e7d0649b7f041ba5c17184008322417a617d31c7b98a6c3c2a161505998a104176616c90538836cc3c12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd5593773b4b64114ae5d906e89f17c137ea7d904ea833547b02b55904fd822ec2d7609670ff38245da0428840d3ecd9e3411760bbb04b387f9cf96a9ec1109b8222c3d36099b06cd85e6cadda0a8b0f458362c3f1617a70b95835ac1056178b069d8305da04216a50f5287a7c2c3e8f0157c8797663cee0d694d6caa7630bb38f017cecc782413e20bf106249f065de01a9d9b99ba1b641112088b728885a943d4a1e9f0b0fb73a5e38273db22e685cadb1b20a8b0538858243ce2096b062482e04182a0999042a82214198986d986028201410de8a19067766b66426e088b617493b54117609670ff3b5a83a5b308a569b4b8e0521b20b530445b8da42d4a1ea56d48b136495361fb70bdb9ef1c11760967624c92a659b220bb6e26cc84dcca3e1fb7767485edbb1b3088978e09cf6c8b9a1f2b065587a2c17161e6b221f6436613aa4b1ef06cc200413ba1fff061a878d43cbe093f059f829041a820c3f5eac859dceef20d6949ac65d6610e20bacf3acc2f4cc53670d7181d99b8c12c6172b0f958328c15161e8b059987a6c17561f656e2064d662c7e7beb045d82dec1b4e088b74886f5661ba26ee73efd957ed6ab1ad59864485f4c3c3a091d362f6d56613aa62cceaacc282c3f2a383b05ed87f6c15160d8b0b958262c1b36a958f4acf016530b1a95984ee85f4dccb216c30f618370c426e3537385c9dc6411b21f5906f785e7c163e0be9064ca8164162a1e6f0ffc82b946ac20ab8f32cc27742fa6c25906f185f8c426e3537385c9dc643eb217ef042f9861419326c833c2a95ca3c4b321371a9bbe16384b32137702c8d4dce1727719046c87d64c30aa0595c2cbe1644c5e1e770b3b87edc2f6e93692a4498a33f0b3c5293f776e1661ad2322f784866166111263373e06830c410627fef497482a243d9286c0f02cc27b48cf9a059a84f87b7380b30889211f830c410627fef0f648c60480e9af998400827743ffe0ac10b7487ba413d20de9042b827dc179e092f0597832bc135e0c4104a087af42f7a9d990576af664114a161d061791ecc8cfa542704db6f6661286161d0617676661112ae99109b8310c3d36099b06cd85e6c15161e8b06c587e2c2d96172b0b35835ac1056178b4308a22643c4a16a50f5285b3c199e8f010f04827c417e20c493e0c835941ab217450f426ba66664ef698e74cc7d64e172ffc0fb4ce22643c4a08d5066a82b5414aa0d550b5287a942d9e0ccf6e74bca0589321f4f0b179343411f20d23514ca77a4136da299b9ed9915de382172b0f95822ac15161e8b06c585aac17560b5b0b6c8258cf0ae0bc3209282d3b89330815054c9c35c7c021f59042a85cac12ca0a8b3ce4622661116a0990f7c85fe5e1220d6904db682673a320c2f04a1822942f46dd1904db91ecc1ad2fa11060282014169e1f4f2b2687bd413ea66e3181d93b542e561f2b1c1d822ec15161e8b047387f9c3d36085b0fcd85d0c1ba609d30ff187a4ceab28240ee8cc7b35c4a19d198be985bd42c5e7bef045d82eec168e0cc70ff3b58643caa16d506b4859a47b0209b71193833ec15f609fb0452b4ba42d9a16cf069d85cec2d76c4a9487085e9c1b0e09170fa787de4837608f906d982534153a6c5eeb0cfe8442caa0b554c0c82295b4321f4f040282383b43309b95c0c837652832e1e9450cd9b8c607670d7314daafa42e561f2b1c1d82a8c15161e8b04b185aac3d360bab0fe18208db882702b1b849de23283317a306e882814108e0cbb063395bb370330b4f06028238330330d8d2b7685e9c3f4e0c67069d85cec19760c17058b8211c114aa7e905a787fe4180a1f4f04dbb4ba42fa6bc51487085b3d11c20db3054e953e34fd317a306ecb2fa413720a0506e893dd43f06abe98fffb560397d31f4f0402826dda5d2c4a956f493dd43f060cd30fe285b3db9d288494ef4d915de382f0b0d6f4c5f4c1ba60a450fc18333c12ca17e936fab8605832208d9785885cac3e5616cf054587a2d11c216ab05d5836ccfc520a9d32e4787a63f06213706e98274c3d36099b06cd82e6c3d260a8b0f458362c1716172b0475835ac3fb60a6b1c1db95830dd31f1d0b6e85e9c3f4e0d3b0b9d833ec2e4e1ee705fd82b9ccec5d2e98452b894325d3088914c082144c5e9c2e98b5287a943d3eece90b0f773a610566779365c7b3a63d36099b06cd85e6c15161e8b06c587e2c2d96172b06b5820ac2f16fd20dc74c789419aa16a50f528227c103ed7690b21884dc3d36179b054587e2c1a9616cb0b358236c2f16af69328f821db5ed3bd210ff88244cfbe25b9704c275da6ca3e087739ed85cac11560a8b06c58792c3d36174b041887fc441de7df17ce08266416a1d3698452be94326d33d81784878da610020c890fffb21a43fc20811060887d243f2e1ed70b1b87e042c82088b0fe682f4c2fa6f2690fc192a642cce0967069d822ec1b760c7b0bd382f9c2c2e08e106b485cc4180a0add0b6e8201414ae179d0f2b8c0ece1ae66e3314d8e0ec2e561f2b054587a2c3d361e3b05d5b71043d2a1f650599823cc19460df306d987a4ce7d1f2698be9ad1a42cce1e6704b3834ec2e7608bb05f387c9c2c2e09d306e990dd43e260db305f987d3368d3b8693bcf87f5b28d35f677234c22ed48d373cd17b0711a6170673190b568283370d309270593834ec11760c17308f721a6100217d30fffa2ea41116170b0685834bc19be0d3f06d98305c2c2e0d3b045d836ec104e1f3b04b3980d495320b777128859fc199a0cb505068598416ea17750470983d42c424d38c5d4c32242fa6ab297f948319414ca16650f248352419661fcd040085d7d195216d5043687c74196ab2a94f54a86a41a760ca70596ac6a42eea0a0d061385cec1af609a70f56826b42d269550d8d4c27749aea1e7d06498374b435309dd041382f9c141a0dd30bba8fa033d5308010b338799c1a76173b041385e9c17ce1f7b05838361c118e09e705069b17c13a616610bba859343c9a0d53057ca82a365530801040692a642cce0d67069d832ec12f6) (ReplayFast.packedGroup 6 0x3831537c7d116157e3831063f7511613ba17d30fff85bd5608a09e305f182acc2d66094f06ff9bb9c16fe088b0b0ea36e3608b1fff57c282f542e1e1fcf0b2f878fc1a7e0b530b0eb7815520ab284d7c2c200419121fff57cc82d4d0f0a0cc105a485d25f10a0b8ec3c2e5be43ffe9c84ddc2f5c15ee0a8b850485832941bda2deac5c2c27742fa61fff72c285b0c13861eb304d982cdc189ebd858f9f87bfc7062ed85844587efc3f9a161d7ac2c25fd6b0b63c92e2f8aeb4124de5858f6ea5a15130a17d50fea82afd930a083f36dc960241be9c9858b7abea13130baf991c18b8614129e828506477861613ba17d30fffb5a1413c60be3055985acc1bfe0c7f6742c222c3f9a161d5b42e36e416fdd685c142a9be32d0b0801064482d0411921ed77f3c7ea163ffe828505ea85c3c3f9e1e3f069f85875bc0ab2858452b1ee42d4a0a9f392b82a64624182858fffabe65a90a0b8f4e42c2cfc2efec8854782a3216114af485ed98b1ee3690b0aed63dc7521610020c894b7c83304169217497c42c21043c821fcd044585875e10ad3b8e442c7e5578a2fb38f842c5a3c11c20dbb05dd85eec1a7608bb065d8599c182e086727c6bbc16102e4a99066aad2e31e0b0aed70bc7dc163dba1fff538275c163dba1fff5e82a9c161b0217690fb4823a415d21f970f7bbac16139e17cf0f17834bc3e5eb3058b57bf414105e088b0b0e82294beaaaf28fe82c5bd5b581bd058f6e87ffdac0a0bd50bea87f543dae170f0fe78597c3c7e0d3f0f9f82afc16a6a9050f668c25c1bea23174a606a416107e1fcd044585875a772de050452a7ca42d4a0a9f054c920bc9cae1f58ef02c7e547076c7b905ed85a9415160a9f0b959f12bac0bea050fca8e0ec5d9e0bdb0fed82a2c1b16172b06cdb8963d40b08a573ac6a8163ffec4050b7aad015840a0cb105c791ecde80a16b6e102c22243ffeac05055885ac41b1e47b37d606b01709a293793bb7bd0163d9ad178da02c7ffc19020997051b87cddeaf1c4058fffbffe4132e1797046b85b5c106e0a37049b87cdc1bae576f044585874199ad3b949c885f5b000b551f0b4b7ffe610020c8904ee87ffd53f2af99537ca77e419820db105d885ec43f620b490ba482e3c189e094f044585875c2f2a77947bc824b548d208bb282c8331c1b4e09670ff38283c2d4a56192677879f33bf31fff7afc82cfc197e1ebf483c7d7e63ffeb9f90f7f8222c2c3ae1790fbb835a5f3f35c5f04bf6e7e62fa6e9f90559babe3d3f3b6f9757c6a7e611121fff065882ac42d6209b10b7b8783c161e1e8f06c787e3c2c9e088f044585874e66e463906b4833350171b6f98fffbfee42efd96f9840eb9be7c1b28d38d37cc7ffc177e0c3f0fdf836fc191e0c7f46bc7abe7c2f21fff05a9a0be43cbe0cdf0fef831dd26f27d1b0b0eb2ee305f309dd0be987ffd31f20a7d04f18378c1bfe0cf704459f46c18fe161d69dc980d4a0b2093b042f834ec2d4a6954cc7cc7ffd21f2eb7959bc9f46c167e84d1050eb6de321f31fff47bc82cfc16ee84d13e8d9decc2df608bb0f9d980d4143a87b8c7bcc35a54ef1f779840083224168208c973bcc2cddfcf1a7798b5b833dc2cee93790b7abfee3b6f3d3b92e39b8da3d6f31fff05bb85adc19ee1f7759bcdccdda6f3161d49bcfd5e4187e1fbf06af836fc185e0dd746bc85fe43cee0d69060e9ccdb1af30c1d409c7d5e68f66897948bc913bc136e16973277835dcedce0c1d399b82fe5aab208a529a9a210312f317f90f6695dbda2f3583730f7645e6c73e0c3ef0bcc2294988da179844482ac42d62fac0ff3cc200419121fff0ba087d043dc21fe10fa48365c19ae1637069b822dc196e0c1d05fcab1e4199aea790f66ac1e3d4f3088905ebbbae416a608a571b485a943d4a175706abbc704c8aedce922e68e0ed38f3d8d9332abb20358f31fd7443c82f5da7720a2d543c8222c16a6d2e90f4b82295c6d2582f046aa0084c6a61e56d43cc35a5a5d21e96c43cc2295c4a2b079a73787a5ba0f30c3f483cc2075c1b1e079e45c9547b40f3080f0b49a51a300f30dbf7fdcc58751a71bfb9cbacb6363bf730b15325b837dbdf730c890b0eb9ee411920b37065bb4ee4adaae368f3dcf2ee5d772d558e3dcf8da5a77187b98fff87bfc1bfe177f6adc82efbd77308ff057fa34e397731fff066f8277c3fbee4b8e9dcc27742fa61fff6adc8278c17c616b3065b8253c1bfe1fcd05bf8222d1b7377ef045d8369c9ce9d5b98fffbc2e5737209a5066b8243dc70208dedcdcc7b7417a61fff775c82cf42e7a1e330b9b822dc149e1e4f0bef827fc17f2beb906b4b5ce37d73088b69b49947c11edeeb98fffb5ae41a6e084f0f6fb8e042dfdd6b985fc8200419121fff4d5c82d043fc20c11545c858db35731fff425cacae41b1e0b8f0697a62e3657308010644a52e41b621fb10b4787c74196a09ad0f538269c1a76173b0b338309c9532090cda5cc7c7486ea6c5eca5cf8e05c9731e0f04e78597d1a7184b98fff8265c146e593f0beb662e619be0d3f69c06a2e6c8be1fd6e45cc24b43d2eb0b8f85cc7f35ba71b0b98f5b829dc2d2e0ab7047b85ddd1a7180b98444bdce4156216b10bc48293c2e020989579082adbee7397390b9bb5ce7a6d208f6cb9cc22251a7209e106f098ac42d2dfb3986ca85e543f2a383b29d082f6c2fb61fdb061d82a2c3d160d8b0fc58292c2d96094b04c5830add2b1dd398fffaeb233a731fff0f1282fe5c4a27918c69cc32242fa681390f0e83474163a094906dfae4e4145a0a7edc9ceb5643f4e173b06bd8349c134e0a7f0400832d43d5a779f04d685a4c1a420af0c09cec0e41abed839066685d7cac7e0b530445822941112e43971b4833542d4a1ea5064f8307db9d28239109b8310c3d36099b0bcd82a2c3d161f8b0b6585cac11d60d6b0bc5a17630473645778e09cf6c8b9a172b0455931f415160d8b063b85aac16b6c2417858790e61216383b0f31b21a4c8ae16a5064f760e6111608a57128831dc1ad2092d263e85d7b6073))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x161d6b5c884dc3d360a8b06a5a0f9417a2b0b8c08ac7b7417a6e415069e8230c19860ac30bc787b7c117e0bdd061ea5857f42a17bf0445858743f9acb90fd0ac222da82a0dd106b4bc854199a1e7f060ebc893e42b094304528358cfa36095b06ad82d6c15da0a8b0f458362c19160bab045587d6411b27cb723e7a9443a82b17770f669587bc82b98150f078597c3cbea5e504a1a7b141abd9815dff285bd5002affe50f6e85f543faa0d01044087f742c7a094376f2600561302ffe584a1a97937fcbb7e504c0a9794114a21370f4d82a2c2d96ff20dbf2f41e5a7ca1f8363f2820fd1af1c7e5fea28222c2c3ad3b905a9b2f9419aa08a54e6272f96147e0a2d3df79fed4ce3dd3e5d2f2820fc16a6088b0b0ebf79307cb0d69254d7f796114a9cc5066a9afd4147dede5841f82d4dcbca0a770452b2c947076fb1105ed797963d9a68b4d2f2c200419121fff7332a599515ca0cc1065882d242e9209970f7b82e3c189e094f0420879042d6eaee50647b31143d9ae6c17d9c93fbb5dcb16f50b47828b42c3ad3b90445b4ba411c20dbb05dd85eec1a7608bb065d8599c182e0867778299e7b15cb1edd0fffa0b943ed208e9057482e5c15eeeb04c172c27742fa61fff7c7285b0c13861eb304d9824dc3f1e1eff0fbba9395bd821fbed272c5bd497dee94504bf7e3963ffeff6506ff828dc1b1e0b3f0bbf82dddc38a09b94782a13442dea0b53464287e55f0b1ff65cbb2820dc3d1e093f057f835ddaeca0aed49bc85bd56df1d765ef60a34e32ecb08896eb282ac42d6217890f0782c3c2c9e170104c482adc1116936505768587542f2088ec9b2ef594111ed3b97eb2a4e44151dfd65851682a3b7acb1ecd57907759613ba17d36732a4595d2ca16f54cb28278c1bc616b3067b87b346d2ec64105bf977bc3c4add20ccb2c27b526f1e96584ee85f4dcdf2a6f904f182f8c2d66ce84c8b2c235c2dae1f372bb785a5c199a1ecd0beb8375cb27e088b49c87399615dab6650f9bb4de36ccbf5a50b7aab0132ccb0dd15d327999610020c8905a0823243f2ee778dd32c200419121fff6cd28282c12161f951c1d82f6c3fb60a8b06c585cac17d6098b06cdb3e9419820cb105a485d24132e1ef705c78313c129e0d697c3282bb42c3a7d1b537c7e19740ca0c8f3b8c9915c6a6e1f59046c8203cc30a0a0f0bfba8164100adfb8d032cd4dd9d321f59046c85fdc199aa059040294b4c2d1dcfa5dbd285bd5b5824e6edbd2c7ffd974a1eff06ff828dc1b1e0d2f059f85dfc177eaba50576ba7e3574b9d3163dc72e961ad258d55ed28235c2dae0837049b87cdc579a0dd70b0ea00137b4b09dd66d2821f43f1eefb90fdf736972b4ab5a57ad2c20754df1b5a5f3dc87afdcdf195a58f0782c3c3d1e164f044785874125a651eecd2fc69419621e8f0fc782d4c114acb24f8d2c200419121fff7652833041b621fb105a485d24132e1ef705c78313c129e0d694c5282224191e092d0b0eaaa943c4a16a50f528283c101e45cd3e13bc70538f1aaa58445930c5394a4a9904eea91a411760da70ff397d9cadd24cef217cb11a43cf99ca5f2348259bd94b17d30fffa52943d661eff0452830b5ee4994a58fffb2294106e1e2f049f85dfc15fea8a54c52c5bd5d14b09ed23d96a2976df20dbee452ec294114af724f852c7f9d0dd1b0a58fff83334aedeef257f92a13442c5a167eff92c24b43c5a09bf04f6ab013de4b1fff0697bf414125a082efb92e9c9415ee09cf0f9782d4dba49a725d1e287ffc16a6cb25550287bfc1ad2088b04f6be7e3964b95c561e2a4c942ed2179741a264c963ffedd25046b8273c2cbe0cdf0fefa6493ba4b1fff5292837fc146e0d2f069f82cfd09a2aa050b7a82bb5e909a52586b4ba49417aa16d70be787afd324bafc555027a49613ba17d35d128278c1bc60be30f9b85abc157eaa05044582bb54c829e2504f6831fb3c4b6035049d834ec3d4e0be72b9482b4c2d4a1ea506068217c3e3e45cd3e13afee3744bd425054085a05540a088b057685f5de44b7beb3fda98994ceb256ed38c49fa34117617a70fd38369c3fce0d3b0b9d87b9c17f60ae767e2b5f43a84b1edd6fe285f543faa1f3d0680822043fba163d044583075104a651f041f62096147e09ed05fa82fac10360a8b05c585f2c1b9645d54de2a3c43bf8babc57760a4de55f8b09ed71e273f16adda71890bd387e9c1a76173b060b82fec1a4e0ae76de2823549a25dbc5df08a6f162caa0b557be86af163dba16f571e287da411d20ae92faaa7313c78be6f951e2c2bb55409c3c58fff87a04130216f70f0782c3c1b1e164f5502835a411160aed328f990bb2b8b1fff066695dbdf38a0c2d06c77e717b38a176941a276716185a1fff06ff834bc1a7e0b3f4268aa8142dea9d395a42787163ffeeec50f77707163ffe1ea50b528247dc9020d9ecf62c597dff71eec5faa287f94132a0d95040abdc152d89d6c58b52a73132d8b1edd0fffab31417aa17d50fea85c3c3f9e1e3f069f87cfc157e0a9f05a985a95398a083f36dc837d43fd6496906c5831e42e960830ce62c5bd42c3ac7b8d662c27742fa61fff7bbcabe647062d8c50b618270c3d6609b30627bb6143dfdd8c58fffaad15988af0c50f87a41e4167df0c58400832243ffefb4505d885ec4171e08410f208283d7a8a088b0b0e85a9411c20dbb0bdd834ec19760d070fa38205c2f8a56190f2c7ed1616a6b6f9620282bb51a728c84d5a2c27742fa61fff04f182f8c156616b304a7837fd9d0af444c1a2c7f3d5f31fd45840ea04e37a8b0801064487ffc1982174905c785875ab71f54584ee85f4c3ffebb8505e1b251413861eb304d982cdc189e1f2f5ec27a5161116161d5ac2725163dba1fff7722836042ed21f69047482ba43f2e1ef704e785f3c3c5eb30506977b9163dba96856a22b31142faa1fd5041a834041102083f36dc91e7c1bea0beb0bf587fac92d20a8b0f458362c3f460ca30f2587eac17b6164b0ba582bac873e5e9f06188a6042e2208a52a5a731175f32) (ReplayFast.packedGroup 5 0x93b069d82f9d4baa09e306f182ffcdc5e0bf952f26b7576baa17bf063f82fe56fc9b5d5f2ea82ffc17f2d594f2eac2fe5ffc9a5d585fcb5a538bab08ff05fca4e53f3ab0bf9736a6e75617f21edd05e987ffdcdaa81d560ea87d0c11860cc30561834dc109ee0d4e0eaffb554bc981d5847fa4e53fdab1fff4f6ab3b54171d9ed58fffa3b543dfeced58445a5b531dab1fff05a9a5b541116b754cb6ac2d4d4da9e6d58457abe634dab0801064487ffd06aa0ccd6c6a83304176217b105a485d24171e084f06278253c10821e4152f287e0c12860c8f69dc82294426eb8d50470836ec177617bb069d822ec1976168f060b8219c102eb4b8dc6ac35a5bf29d8d58f6e82f4c3ffedb5549cab7d5411860cc30561834ddc1ab1edf045f82ffc17ba0c3d4b0a85bfbbeab080152f2a3d543e820cb759ca63d563ffe97555baac37fc167ebb94cbaac27742fa6fe9504f18378c2d6653eeddaaeda1418fddb5584ee85f4c3ffe1f430b618270c3d6609b3059b87bfd4bca09437ac287efb06ab09dd0be987ffd44aa1fbd043e87d0c3d8609c30f59826cc166e0c4f04de87ccc3dfea5e50fc1a655412861fbeccaac229419120c43109bb89443d360b9b0bcd87ddc15160b8b0fc5835a4125a166b053585e2ccbfab655045d85bec10ce6332db2ac20043e760a2706f387f9cc06a0dd304e9824343fc6169306a9826d4163e09450b6095d2415420b813e0c9cadb44ab09dd49caa115414fa0cb704a782ffcae52a5e505f3834ec1276fd95067bb11542dea603569dc7115612860c7ec22ac200419121fff73ca83304176217b105a482e3c109ea5e504a18323dfb2a16b70496835a4114a21376fcae5e54141ea469045d8331c3fce5f672b7495864b74d9795f674a81e3cf2b1fff55ca85bfc167ea5e55dcac250c3ffe0bbf0452b1ee3572b08017f4a87d05fcf2b39584a182295432993958fff830dc131e177f057fbfa53fb2b1fff66ca8275c3e1e0b3f0f5faf4539b2bf59505ffb4ba3eb2bc9957ff2b56563dba0bd30fff8230c19860ac3069b8213c3dbe0bdd061ebe8542dfdc9958fffa0654114aa195408a85bfd8f720bbed0cac34dd8f720bd6c0cac213da5d1fe95eb4a820dc3d1e1e2f0f1f824fc3efe0cff52f28250d00f1d6958f6ebf2541b021f69047482ba4172e0af70be785cbc155efd050417a97943c8608a54e62b5b143d4a0acf046791d541ab1fc958f6e82f4d7a2a0b3d067182b8c3dc61e330b9b8293c2fbe16bf498a821fc11166e9f0452a7c55be2a0ccd0f66823dc1afe0d69060e9fed4f7de62656548822ec2caa0b55060282015e149df1584f6a2c533e2b16a50f5287e7c2e3e4e9f046c97d341916168b04c582a2c3d160d8b0b65859ac1ad6082b4ea49eadc150af690c58ac3074e66e0d692c0f823db262b16f5044585875a772d36941f2ac2e37a2b0889408a85a0413c20de1046b85b5c3c6ea5e504a18375d522a088b0b0e884dc3d360a8b06a585f45c0f21696d48ac33341116)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd37045b85875cbaa0bd6e15ac7ffda96a170f05c78213c3c9e161d06478250d4bca47b30bfc85adba96bc5d50fffbe2d4167e0cbf0f5fa94d3f16b1fff739aaa2d411c6a53504ff6a2d63ffe90b50b7f834fdcbaa0a1d05df642d73a6ae53565eaadcd5cbaa1edd05e98230c19860ac305ff82f74187a0bf94b0a6dcd617f2fe950b0e831fbce6b1fff0fa187cfc2ffe1eff72ea858743f7d9b35e69aa2cd43e7e17ff449a62cd7a66af3358fe787abdf3a9d335d19a85c3c3c9e8934d19ac7ffd7a6a09ff069fa24d37a6bed35045bb14d33a6b0abf529a7b4d74a6a08e3629a734d63ffe1ee104cb85e5c146e0937729ac7cdd4a6b0bf97f4a714d63ffe89350f6b85c3c3f9e1e3f069f87cfc157ec034c49aee7543c4a0cd5056abe755e46a084f044482fe54bca0c43109b87a6c13360d9b0bcd85a943d4a0a8b0f458362c3f160a0f040785b2c2e5608eb06b5820ac3fb6178b47808e0edf3b1f2358644bb0d411920d37059bbf9e417f216a50f5285d5c1aaeece9109b7b0d63ffe9fd5521a87d0c3dfe1f770bfca97941286f9f8d21ae00d5706a93950bfc835db706b09dd0be9b00d413c60be30b5982ffc19ee17f952f2b894412860ccd5daa700d617f28114c01ac7ffc2dfe0b770bfcbdf533fab1fff62eaadf542dfe0bf97beaf07154bc9b7d5edea87d0c17f2a5e5109b85a943d4a179f767482c7bb7abcbd555ea87afd4ba9abd5c5eaab75397ab1fdf52ea62f5613ba17d30b7ab4ee4c06a) (ReplayFast.packedGroup 3 0x1fff403a85da43f2e1ef70f67834bc3e5e16af529a601d611121fff5bda832c43f120d970b7b8363c3f1e164f529a6ded611120bd30fffb6ad4134a0da505d285e943eae0cd704878373c18be0a5f0faf8237c15be16df06ef82f7c17120c337ada8257c17f26d9f0452ba29410ee1ecd04f69ab5beb6b0bf905a985874111608a57cda8f6057f2216fafcdafdad4e66ee9b50fe6b7ca3d36b16a50f528227c103e73db22e687cac19561e8b05c5879ac1b96aeb505f88582417020c190f426bad63c127df10f389a563ed6b1f83109b87a6c151608eb042a8798d756a1fcd5c746ead7cb820b5eed5ae6cd415dacab50bcbbccd3956b1fff615a87b5c2c6e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| pos 38 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| pos 38 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| pos 38 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 124)) (b1 : f 1 = true) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b38 : f 38 = false) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 8, 25, 32, 41, 65, 76, 87, 90, 113, 152, 168, 193, 207, 213, 249] := by
    by_contra hno
    have : (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| pos 38 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 8 ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 152 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h8, h25, h32, h41, h65, h76, h87, h90, h113, h152, h168, h193, h207, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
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
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b1 b4 b12 b16 b20 b32 b38 b43 b45 b56 b76 b84 b96 b103 b106 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
