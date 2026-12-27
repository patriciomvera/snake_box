import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(31,true,true),(61,true,false),(59,true,true),(31,false,true),(55,true,true),(59,false,false),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(31,true,false),(61,true,false),(59,true,true),(31,false,true),(55,true,true),(59,false,false),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ (s i == s 0) = true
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
  (∀ z ∈ ([(37,true,true),(31,true,true),(61,true,false),(59,true,true),(31,false,true),(55,true,true),(59,false,false),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(37,true,false),(31,true,true),(61,true,false),(59,true,true),(31,false,true),(55,true,true),(59,false,false),(52,false,false),(38,false,true),(7,false,true),(38,true,false),(41,false,true),(52,true,false),(47,true,true),(42,false,true),(42,true,false),(63,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → Packed34Bank.R0.H1 := by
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

end Packed34Bank.R1

namespace Packed34Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 13087367299) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245)))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 84122371432583)))) (.fork (.fork (leaf 92918464454791) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110511187370117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42334217674757)))))) (.fork (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044))))) (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 96217938911367)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072140)) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114908697043081))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))) (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))) (.fork (leaf 28039358603267) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))) (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 30238650327047))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517438318590189256710) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782145159)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945329673)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301)))))) (.fork (.fork (.fork (.fork (leaf 119307280507029) (leaf 88520954912905)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))))) (.fork (.fork (.fork (.fork (leaf 1302559) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 53330676293661)) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))) (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 106113677861009) (.fork (leaf 1335331) (leaf 54428308889603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125905692565637) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127548389367904913555996806) (leaf 127550160291368085293949090)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))))) (.fork (.fork (.fork (leaf 1384489) (leaf 57727112241189)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525))) (.fork (leaf 128104447402149) (.fork (leaf 128104984289445) (leaf 128152926073696271925018760)))))) (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 1400875)))) (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))))) (.fork (.fork (.fork (leaf 59927477723179) (leaf 33538124849165)) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 96218744414351))))) (.fork (.fork (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673)))) (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834773)) (.fork (leaf 64325524299827) (.fork (leaf 64324987412501) (leaf 64325524299813)))) (.fork (.fork (leaf 64325524299797) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 34638307680279) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))))) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (leaf 106115288719529)) (.fork (leaf 106115288719513) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 106115288604825) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 35738221912093) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 4362592317)))))) (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295)))) (.fork (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55530236715013))) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 125908377182341)))) (.fork (.fork (leaf 136617030250594996665729156) (leaf 1630279)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767))))) (.fork (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023109831)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 1646665) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128107132035271)) (.fork (leaf 128107132035269) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 59929625469003) (.fork (leaf 59929625468997) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 131405666967751) (leaf 114912858267791)))))) (.fork (.fork (.fork (.fork (leaf 122609573945487) (leaf 131405666967695)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815581685712470158)) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 1744981)))) (.fork (.fork (leaf 64327672045589) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609976631447) (leaf 118211661586583)) (.fork (leaf 135804116164759) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 53332287332425) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553)))) (.fork (.fork (leaf 119311441764505) (.fork (leaf 119311441666201) (leaf 119311307448473))) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (leaf 53332555767885)) (.fork (leaf 53332555767837) (.fork (leaf 53332555702301) (leaf 121510330736797))))) (.fork (.fork (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699514015))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332555800609)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6778806307) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834))) (.fork (leaf 15504023779) (.fork (leaf 15369789635) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309313731) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)))) (.fork (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))) (.fork (leaf 130307497681061) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61029942616163) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 147498100659037338362216648))) (.fork (leaf 147498100659037338362216616) (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512))))) (.fork (.fork (.fork (leaf 1941613) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 62129722466349) (leaf 139104127590573)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 1957999) (leaf 69826572574823))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 110621361574202983892762670))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (leaf 62129856913457)) (.fork (leaf 62129722695729) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451))) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))))) (.fork (.fork (.fork (.fork (leaf 2007157) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 112434676543674628493180980) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204310323415) (leaf 135805189939383)))) (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 66528440393833) (leaf 66528440295513))) (.fork (leaf 66528306077785) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332443))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 17114816699))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 141304224768245) (leaf 141304224768237)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067180253)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889919)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 154751987681179281534091488) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227337) (leaf 4260105)) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4342025))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227345)))) (.fork (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4243763)) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4227389) (leaf 4243773)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211039))) (.fork (leaf 4260191) (.fork (leaf 4292959) (leaf 4227425))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260193) (leaf 4292961)) (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043)))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4596271) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4473223) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4522397) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4571561) (leaf 4407723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4555183) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4424129) (leaf 4489665))) (.fork (leaf 4440517) (.fork (leaf 4424137) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4440523)))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063))))) (.fork (.fork (.fork (leaf 4538831) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4407779) (leaf 4440547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (leaf 4424169)) (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 4506089))))) (.fork (.fork (.fork (leaf 4588009) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4456951) (leaf 4473335))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))))) (.fork (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4424193)))) (.fork (.fork (leaf 4489729) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731))))) (.fork (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955)))))) (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868)))) (.fork (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 745507)))) (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))))) (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))))) (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677884462)))) (.fork (.fork (leaf 16308879406) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 12214558774)))))) (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 745539) (leaf 1794115))) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 1990723))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 9866141827) (.fork (leaf 10939949187) (leaf 37934023614467)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028))) (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 81000833945388945089052676)))))) (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 112710479093893)) (.fork (leaf 112711552835717) (.fork (leaf 9346855575561) (leaf 88520417992845)))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 15944596496389)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 99516339626117))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 118209782210711)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 123318403422882320981606548) (leaf 1946378259)))) (.fork (.fork (leaf 2080595987) (.fork (leaf 12550660251) (leaf 121506572230805))) (.fork (leaf 34636696870935) (.fork (leaf 105014032031895) (leaf 122606218076311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 88859811120685952352403462)) (.fork (leaf 22542605918217) (.fork (leaf 128105521160359) (leaf 128105521160357)))) (.fork (.fork (leaf 59927477723173) (leaf 90673421184014633310388236)) (.fork (leaf 61026049810471) (.fork (leaf 34637770743823) (leaf 61027123585067))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 93091568025196665124454420)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 30239992635415) (leaf 65424633258023)))) (.fork (.fork (leaf 65425170161687) (.fork (leaf 93696104703966975552176150) (leaf 100617327796375))) (.fork (leaf 1564735) (.fork (leaf 140200686117047) (leaf 55531042054213)))))) (.fork (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125907840311429)))) (.fork (.fork (leaf 56629748359175) (leaf 127007486173319)) (.fork (leaf 128106595147973) (.fork (leaf 112713566560397) (leaf 121509793849485))))) (.fork (.fork (.fork (leaf 121510062301325) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 113813078204559) (.fork (leaf 139639713815582235803828366) (leaf 114912858316945))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 64327672045637) (leaf 51132995510293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 121510599237781) (leaf 119311307415701)))) (.fork (.fork (leaf 141453323896928613806145684) (leaf 119311441748119)) (.fork (leaf 122610110881943) (.fork (leaf 105181121517887267174711324) (leaf 139103053717709))))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 53332690051153)) (.fork (leaf 53332555800657) (.fork (leaf 106390194929471084095537184) (leaf 16309330147)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 134705544192165) (leaf 65427989127267))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 62129856913489)) (.fork (leaf 62129722695761) (.fork (leaf 66528306045013) (leaf 16980599003)))) (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 139105067245757) (.fork (leaf 4227341) (leaf 4309263))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4292909)) (.fork (leaf 4276533) (.fork (leaf 4276549) (leaf 4260169)))) (.fork (.fork (leaf 4342089) (.fork (leaf 4211027) (leaf 4276563))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4325725) (leaf 4325727)))) (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4309357) (leaf 4505991))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4473269)) (.fork (leaf 4522423) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4555241) (leaf 4424181))) (.fork (leaf 4407799) (.fork (leaf 13690830859) (leaf 13691347020)))))) (.fork (.fork (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 112160387203096) (.fork (leaf 13690830883) (leaf 13691543628)))) (.fork (.fork (leaf 112161460944936) (.fork (leaf 112161729380396) (leaf 112161863598126))) (.fork (leaf 100067638165556) (.fork (leaf 112162266251316) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 942147)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 13690953804) (leaf 14698512460))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 64))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [17, 23, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.sepC 20 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 3 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 11 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 5 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 5 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 40, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), (sz.lift (by decide) (m.bitC 46 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed34Bank.Shared0


namespace Packed34Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1e1c0e1d030e8287008761c1c0c1d020e8207000770ff607f681fb437d817db01f60ef6837b017b7827b007b43dda0eec06ed86bb02bb405da1cec0cedc09d811da00ed0fb607b6c0ed836da0b6c036df0eb606b6815b412d802db0f360736819b414d804db871b031b408da086c006d87eb03eb40f58375bc1758075a1dad06d602d6c1358035a1eac0eadc0d58155a02ad0e560656c0958115a00ac1f2df83cb01cb4365a0b2c032d874b034b40a5a092c012dc3c581c5a062d05160116c3858185a042c082de002c1fcd07e681f306f360bcc03cd0ee606e6e05cc09cd00e687b303b3606cc0acd01660e66f833301334119a00cc1f4d83d301d34369a0b4c034dc3a981a9a054d04a600a6c3c981c9a064c0a4de024c1c4d0626811302136004c1f8d07c603c6e1b8c0b8d01c6876303636058c098d00c60f46fe0e8c068d054680a3072360c8c048d0446802307c370786038686c341618061b0e8606868143024378043078341c1a060c0a0d808307034181a040c080dc00183fea0ff503fa0dfac17e807ea1df40df5f02fa04fa807d43de81deb037a0d7a82bd405e839eb833d013d411ea00f41f7583dd01dd436e816ebc06e83aea0d7502ba04bac02e83cea0e740675c14e804ea1c75063a023ac10e800ea1fb40fb5f81ed06ed4176a03b41db5836d016d4136a01b41eb5c1d680d6a0ab5015a0e5ac1968096a08b400b5e1f340f35039a86cd02cd603341d35069a029ae093401350f1a838d018d60a3402350e1a061af810d020d4006a1fd40fd581f506f5417aa03d41dd5c1ba80baa09d500ea0f6ac1da80daa0ad402d5e1cd40cd5026a8235003561f540f5503aa0daae0b5403550eaa835501556095401550f2a072aff032a052a8095438a818ab022a042a801543f281f2b81e506e54172a03941d958365016541328032bc3d281d2a0695054a014ac3928192a0495044a004ae1f140f15038a86c502c5603141d15068a028af8245004543c2a0e140615828500854382a0c140415c1028002a1fe507f203f2c37c817ca03e41de5e0de405e504f2807907b960ee406e505720172e1ce40ce502728239003961f640f6503b20db2fc16c806ca1d6506b202b2c12c802ca1e6507320332e0a6402650e32831901196086400650fd207d2f03d20dd282e9407483b4b06d202d28269006970f52075281a941548054b0e520652812902297c01483e4a0f2503920d92c1648064a1d2506920292e092401250f128389018960a2402250e120612f02120412800943f881f8b03e20de282f100f170ee206e2817141388038b0f62076281b102b17f01620e62833140988118b00620fa283d140e88368b82d100d143a8a0d4405458251005143c881c8bc0c88148a02450e220622c0888108a00441f85c1f080f0a1b8505c201c2c3b081b0a05840985f00c20f4283a140d08150b01420e42832140908110b802107c141e0a07041b0582c100c143a081a0bc0a08120a01050f020702c0c08140a02041c05c1808080a080500020ffcc1ff00ff21bf80bf9f80fe077e41bf205f809f9807e07be41df206f81af9c15f005f21cf9067c027cc11f001f21f780f79e07781b7905bc80de075e60d78057904bc00bce1e780e79033c829e009e61c780c79023c043cf801e07ee41f7207b81bb982ee00ee43b720db805b9c137003721eb9075c035cc157005721cb80cb9e04b808b9005c87ce03ce607381b39059c019ce1d380d39029c824e004e61e380e39031c051cff808e070e4187204380839800e07f641fb207d81bd9c17b007b21dd906ec02ecc13b003b21ed80ed9e06d80ad9016c87360336604d808d9006c87d603d6703ac0dac82d6406b03ab306ac02ac825600567c3cb01cb20659052c012cc38b018b20459042c002ce1f980f9903cc86e602e6603981d9906cc02ccf04cc00cc87a641d300d33054c014c872603267024c044c802643e301e33038c0d8c82c600c67e1d180d19028c8246004661e180e19030c8286008670e0c060c81064103000330ff407f481fa06fa782fa00fa43bd20de805e9827a007a43dd01dd381ba02ba405d21ce80ce9813a023a401d03ed3e0f6807690db482da00da61d680d6902b4825a005a70f340734819a414d004d30e340634811a021a7801a07ea41f5207a81ba982ea00ea43b501b53816a026a403521ea80ea981aa02aa405503953f832a012a4115200a81f2983ca01ca436520b280329c3a501a52052904940094c3c501c5206280a29e02281c290614810a020a600281fc907e481f206f2705e401e4877241b900b9304e400e487b203b27c0d90159202c90e640664c0990119200c90fa407a4e07481b4905a480d2075260d48054904a400a4f0f24072481924149004930e24062481120212700240fc483e240f10371305c401c4876203627e0588098900c487a203a2606880a89014487220322702440444802243e101e1303840d8482c200c278742034240a12090801098782038240c101413808207024181204080809800207fc41fe00fe3e1bf00bf101f8877c037c605f009f100f887bc03bc703780d7882bc405e039e306780278823c003c787dc03dc40ee21b700b7180dc075c41ae00ae3825c005c43ce20e700671829c009c438e018e3fc08e010e200710fd807d8c0f6037620bb101d80ed8e0db005b104d8806c07ac60eb006b105580158f0e580658812c4116001630f98079881cc43660166380cc074c41a6205300931804c078c41c600c63e0a3002310e18830c010c6083000310fe883f401f470de805e880f443ba01ba302e804e8807407b4783b401b4415a202d01cd183340134411a001a387d403d440ea21b500b5180d4075441aa00aa3f04a800a8879441ca00ca3052801288714418a008a38214001443f220f90079186e402e4407203b23c1b200b22099100c80f48c1d200d220a900291c39201922049104480048c3e201e2207101b11f05880188874441a200a2304880088878441c200c2382840084438220c1004118204000443fc01fc3c0fc037c20be101f00ef0c1bc00bc209e001e1c3dc01dc206e105700170c39c019c204e008e1fc01c03ec20f6103b00db0c16c006c21d6106b002b0e096001610f308398019860a6002610e300630f02300430801843f401f4303d00dd082e800e870ed006d081684134003430f50075081a802a87c054039420ca102500450c01403e420f2103900d90e0b2003210e90834801486092001210f100710f03100510808843840184302100410800807f0707e003e086f04178007830ee006e0817002707e01c01ec1076081b002b0602c01cc1066081300230700600fa083d040e80368305a001a087500350781500250402821e400e4181900290404803883831001104108200401f8183e001e0437001703e03801d8106c081600260601801e81074081a002a0701400e40832040900110300400f8083c001c0786c002c0406021d000d0181400240402003c03838001804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8b0bb58232c19d6081b1f8c829144133235116d44fc6614f22b19071085be42e623010958cc200c5b523a690722820e46c320c5f0f7c8290c2d721f1f07328b86617c60dc49b0cc200410060a650f92822942e620c930f90837143e3e16b9065c8290c19be0df91254820fa6fd3080104018ebc44e521f1f07328b2a45b520e450fc28328c14f23a6905218390c187a3369056d85b6c1d160d8b04cd820ec197608cb067587f6c2f2622c90ffe82c9415f2083f046a83acc1846091299b4c7ff47f520a830ff58af441d160c5f041d832ec15f21793041f8308c11aa0eb29d34c30041d520817050b8245c12f61f7b0b7d8381c160e0e87057d8aaa27f531ffd072182a0c57a20c5f057c820fc106608d505ca4b6a618020ea9046382b1c2d8e097b0fbd833ec1cf60c8706838221c555309410454832a41b8238489654c20e469530be31054492a616aa0d949c54c231c148928a9873d8c2a612f608c69054c37143f262f298fb58362c18752729860087ff4100608c514f08a1247c923bc9055c85ae41972094105218337c1cf617c304bd82c1c19520c09061e85b545ec20beb0bf583a2c1b160adb061d82aec150637c98fc98250c13653bc984008200c1c8a1f85053c8328c14860e43061e8dd2415b616db07458362c133608cb06758206c719222c9862f8f3263e4a17310650824841cd938c99e8482be41152083f0bc4823546bc137498ffe82a0c57a20c5f1e848b5242f1208a896a4c2be4107e08d51af08b22462931feb10a4c3a2c19753e49860083aa4102e0a17048b825ec3ef616fb070382c1c1d0e0afb1a704e1262e1220e09424c224c14ca0a0d062f8f0241c8a1f850f7c82be4107e3d090454832a42f120c091af087fac10360e8b06c5836ac17d60cbb0b6d8c22412f61f1704718b2263ffa0e430541830f410660eb29844c300410060e7b040b8250414860d4106448390c3e7227609e84c300410060b070b8387c1c12f60b7b0fbd839ec190e081706fd8341c12820a430f618ef8278130c010ffe8200c157216b9065c8250419be0e7b057d825ec2df60b07048b832a414860c090be18bd8417d617eb07458362c15b60abb061e826cc4de308d305414ebc61d520803071088d4468e22c7105328399418be1f1f0b7c82ac43f0a0a450bb885ae43fa21fc51d38825ec160e08a906a4837a4150e0e8705bd87dec124e0a170bd2899c62e460a429d38c3aa4190e0e271138c37a415ea0da49638c3ac460e13471868387dec3e0e28718464822a260e308030bb882d446ba232310fc282914107209c314d887c7c138a1f6b06c5830ec728129b1840087f1419720cdf1e98820ec18760e8b06c582a2c2fd60bdb0fc083734616209e304698330a61631ffd040182a0c76a217c306048290c19523331840b825ec160d3d318ffe8200c3f26179304f18204c150617c305098290c18be0c170bd282dec124d3231860087ff410060a790fd085be417f208a9062f82c1c12f6081705218390c77a30a8315e8c284c67a317930452820ec5ba30e8b04754d74610020adb0b6d8376c1d160d8b062582fac107608cb06758212c3f0217311ca087c7c51a20a790b7c8e04251a308010fc2832e419be3b510ba0830f466213b518b6a8bd8256a30eb1042e833c246a308c71f208b54612f60c869aa8c300410060a6507328317c3e3e29e112288250415f616fb048b89c441c8a0a450b5c87be414852451875485be415620a450bb889c443fa20817050b825ec3ef60b0707438f64611522d9186a4837a26b230bd10f8f8e6461cca394094c8c21746181319186008381c1a0e298104bd87dec1cf608170f8382b1c4e2208a90654829143f821fa104a04c246128609929048c231c3f093f1184bd8205c4e21371185fc8290a4e2308030fb185d8c14853311840082b6c1bb60e8b06258266c1096096d1888c37343f0121118ffe82a0c18460eb3045985b5415a52a118ffe82ec418be09e3050982a0a6823083b0bc9490461c860a829c08c7c9418bd28118b7c8291260230c5f053287c927fc3097b073d4bf863ffa17a3063182a0a77c30ea905e8828842ee2170904d8837a26bc30a79057c83654107d29e1860083aa4118e0ac70b63825ec3ef60cfb073d8321c1a0e08871f208d38611520ca904a085c2417a220e186f485e642ee12f61841c832e44ec30e15066f4ed8615520db3045e832f41bf93d618454832a42e9225618444837a272c308010ffe82a441d22388104b28b48475421f8105458262c1716084b07458362c2f160c4b06d5821ac1336083b074d85cac1bb633211b9082e7416c617930fc98c68418060d430f968c50263431ffd05418388c150a0e85066a822e275430801054883a4471022d210fc082a2c17160e8b0bc5820ec2e56332105b18e5026e430aa906d9831cc14e60d689990c2aa415fe1ebf06b44b48610021ffd06a682d34117e0a7f1a008c5041d16099a9b10c300450420ca90f838221c3ef60cfb06838319c15e217c10b764a08618020dc104108ff0615e222c10b764df061d520af10678820c419620de891e0c30046d8208a90f838221c3ef60cfb06838319c19e217a105764db0618020da104308ab0619e20aed1160c341c79831f7b04334b30618020e070583833c41b4208a89860c39ec2ef6097b0fbd8381c160e0e8715a0c22a419520ea90578833c41a32179906f44e5061b3a0be30fc94c506173a0b6305364f90618020ea9056385b1c3ef60cfb06838221c11520ca906d0835242ee20d1906f44c1063f0a0887067d85b1a5f030c01073d8371c1c4e09410ba285fe415620da496c0c25041bd2177b1cc0c7dec1d0d298184018381c1a0e097b0fbd8205c158e0e450fc28328c3ec60a429e40c30041d520a51072885dc2710308010554837bc2fde0c1f0fc0835a417163b018bc585caa56030803054a87c542d860de5052187c9c19f60e169480c200c1cf608fb057d825ec19f616fb045387c9c122e0de5052185b0c11293401840082aa415160d2b0fc0825fc1ad1) (ReplayFast.packedGroup 6 0x81706338250414860e2d042e85bb2531b08a9065485e24751a308d06ca8b2d4107d3a8d860083aa42eaa0cd5041f8337c1692248d8f84832245b01288d96a8837a2611b08010ffe87fac10360c1b07458362c2f16086b0b6d8332c15d61f25045285cc412420a1307428f8361cc60a829706c30041d520a7913fa8a3d43eca0ae5048285d1c3e8e097b05bd82c1c1af60a8704548b1d4195137f58544825024feb0c01040187e8418c208a905838221c12f60cfb0ba38205c18ce0a43147a831943eca0ae50702837bc71ea0ba30f6187db413aa099d1c3a4e3d610ba0aec947acb0d41bde096504ea8358c5ae937758754822a419520b490b84837a246eb0941042e8d8825aeb37350f6788ad41c0e0d0704bd87dec1cf60c870f8382cf418020ea90454832a43f422c7584a085c2448eb174906f44e1d610021ffd040183884180a17f905218317c1c862bd1054182b6c1bb60e8b0625821ac109629b587428c4d4190921b585ca8c5241d652eb58ffe82f8c728220a9041d838e4473122b5842e8f252796b0e8b041d4b2d619920b3d0454492d6426a1f1e9c5ac317418620af0985ac284c18be3f35842e82ec419e137358400839641a1a091b058d83a2c2f160a8b053583a14726b17610f7087e02626b1f410fc0484d617c631391ca04b8d6199208a89b1ac2dec1bf5263584018224c14860ce3111ac205c12f61f16961ac300410063965176a82e141946271114c08205c122e097b0b7d82bec4d2a0a6507328317c3e3e16f904a082f442ee209b107528dfe25dab356514aa89d542daa0cdf1a6a83914444a0dd50f674d35661aa09b904bd8381c632930d58401839ec102e2b55052189d561bf208d5041f4ad5618020db904dc8250419be09f905aa820fa72ab0e8b05ad4a55618023de5041c8a4543d9e231506ce8ea541c8631950f7c82fe418be383905e0825041cf6177b04bd87dec160e0e8719ca87c7c1bc620a899cac3aa419721fd1066f837a457320bdd14cac5d241151319584018290c122e16fb057d89a5610ba26e49d4acd25456a23cd91a5487c7a792b26e50b9e8c302692b08010ffe85f0c3df20df905418317c107e16db06c58232c19d6081b1ad248c562e7a31909e8ac26e43d723515852182fe41281391586698b662522b1ffd072c838f41a1a091b068d82c6c1d160d8b0bc5823ac15b61f6b0b5d826cc1d663be50541897641846083f045282be418bd3be58ffe8ae6412863da5066f4f7961c8a0d9d111287b3c1cb234e506868278c7dcb171b0fc987e2c1c7526e58600833c415e20ba104a08f39617a239390f8f4d3963ffa0e59071e8343412360b1b0b8d83a2c2f161f8b056d85aec1c762365854183acc184617929ab2c30047cca0ea89cb2c30041d520ba315d28f99614ca0e65062f87c7c2df21ef91e6c8a6041c8a08c70663825ec16f60e7b06438209c12820bd10bb8826c41d4a2dd895d2c829418be0c6314d24f6961b8a0cb90f8f4d6963e4a0d950f9085cc2534b3c25074585dac5fc216db06c58232c19d6081b0f92824c410ba0cf107038a60412f60839040b8d862414b0af90b7c820fc6a4a1ecf072c87d54664b0d0d048d8f4961d160adb17f04d49618c608d517f0897642db60e8b06c585dac11960ceb040d82cf45631322586e8837a2444b0b3d104c4f0963ffa08eb056d82a0c3f86082304524c0963ffa1ebf05ce894e43d9e0e59051e88a145a8a0c5f136287e8c14c60a83056d85b6c638b0e8b06c582d6c12b636c585be82ff24d8b2ac506ea83432558b08010ffe8246c1636171b074585e2c3f160a8b056d8366c1c7617930fc98284c15060d4304b688d163ec209e10fc04b5166f0a096314a2837545ef129458f8f8f91459521f849f22c231c12f60dc7071385d1417620da50bd2823d41026083f0bc987d54508b0e3b1822c34343f16171a9fc2c37a413623a709bc2c200414f20af9041f87d541a1a091b058d83a2c2f160a8b0ff5828ac1b360d95042487e0413c20a290f608258c12d922858401829941cca0a0d062f87c7c12c62f79053c85be43df20af91e6c820fc63f20d4105e88a1641c0e09070683825ec16f61f7b040b837ec104e0ac70521839141c860ac30f6183494144217b506048976419be0e8b06d582fac3e720e149bfcc3aa4100608c70fe383914144a08250561821d414860de914fcce604142d31f9860087ff410060941057d85bec122e0a430721897641d160b5b065d82ff41d660833187cc2df415063e3904ad4bde650f22d790fc285ae4197223b91ddc896e419bd2d79860083aa4118e0ac704bd87dec1cf617fb06438389c1a0e0941055885dc419e220590fe8837a4123a16c905304a1e615720bd10fc282b1c3ef60d07142c49ee613120a209ddcc20e419722b99066f48ee610060a43132c8a2e26b73097b0703496e610021ffd0be182a0c15b60ddb07458312c10560beb04cd8212c76a209090fc087d841cda0ea106144a2e61d52080305218f364182e0a17055882dec3ef61771049383a1c3fa21fc51138494e61a7a21989c9cc2d4442b23590989ccbca41789213986c587daa7c730d8b0b6d4b8e63ffa2bd105418200415b616db07458362c133608cb06758f32270731771049887c9411d60ceb07458362c107616db0bc98a8443f2523d9861387dec17f52dd986f4821d4104925d98ffe87fac15b60b9510ecc20cc15053ed985f582d6c1a760cbb070a85ff4136617bd05694f36618020803055c85ae471b30941146cc290c61b30afb0b7d8245a7eb30c01075487e14118e0ac704bd87dec1cf617fb06438389c1a0e385904a082ac454b12159861d82f8c1b161f6b05e2499661c0e097b040b4a9662ee20cf1102c87f441bd20d49048e8298270b30bd1142cc2ec42ee13059843a8349240b30ea90bb8821943fa20af506f44ee661a0e0af095ccc5b5411a62d9891ccc2a0c7b330e8b056d4b66613663599848a8966615760d8b0bf54a66615160e8b0525486663ffa37e905d187e8c14c60a83056d85b6c1d16)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0717d18d50c3ef60bf9119e4b98e10060c8707438da8c12f61f7b04638285c1c8a0a450b5c8dc4270c70c3113014a18e190e36a31031c25ec2df238a897d1c200c1c0e0d0704bd87dec102e0ac71ad18290a5b472bed05fe4d68e2d720e4492d1c30cc196539a387458bbf25347170705bd85e1a43470e130bba832925d470c5d05784da8e18020c870743825ec3ef608c70bbd8a40a59470c59052c8396468020e8b05258266c3fc20c6c9791c36cc6e47083b1391c3a2c6df93b2393ce82ff256470c0b05fe4cc8e13c638c29191c36cc14ca090d05fe8302c7247091304b987f6c42470d8b05dd4f88e3dca0e149711c20ec1c760e8b0fc5834ac11b6279d0bfe4f08e70460bfd0bfe821f4778538238ffe82d6c11b60e8b0fc582b6c1c763ec305414ef0e15521ffd06d98b6f41d16083b1f6182a0c3db629c38bc585cac2f763abc9f61c298c13c609929b61c21f45b7926c3875482ecc1762085d057882634104a0ab50fa24930e17620d5e9c61c298c3f2528c3848689e74468617929fa1c3a2c10552f438554836cc126a0b350b9a8e5945da923439e5a834aa7a87395505fe4b50e3fa20de89aa1c30041c0e0d0704bd87dec1cf60ac714814b90e10063cd9052183914615208169921c3004118e0cc70563825ec16f61f7b073d8209c1a0e094105e882ae47c05278386d9835ac11d60dbb06a2825cc1c2608a49ac1c37f47d060b5b14c1c7bb41d16179a90c1c25f41d393e838ffe82d6c2eb60e8b06c582b6c14b60a8304f18387259070e45052287be479b1388386008231c158e097b0fbd839ec190e0d071a814ec0e1af616dd05bd8379a46070991073f4f40e1c0e1fc71f014d40e1282395d05e885dc25207225d04a04c40e12820db905214f80e1a4a098d0bb84d80e13220b8e9301ce5742ee13a038bb2823941a3d320384c882a442f9d3c03851a85f542d9d34038554836cc10fa3fbc9401c7ff4150616db05998362c14f6090a93fec7fd413ea1f9495fec3894161a1fa491fec20041ae2091905e485d04142139fd85b087e0253fb0acb07384c7f6155217fd040c828a25dfb0db31b7ec36ec12e526fd843c8309275fb08930bd387c5c797922fd94be835c279fb247504544b3f6105a16ec9a7ec30041d5217a70633825ec19f60e7b06438221c7b2209409dbec2a2c1716084b074585e2c1896083b0bdd8376c4339297d8490839c262fb08010545836ec3f02219d04908cef274fb0c67153ec33ec110d327d96de82ff244fb17a71e3ecff8412812c7d85ad8236c1d161f8b056d836ec1c762cbc9fdec35a412e608ab0625821ea777b393504004aef61c26097299dec39c412760c4b04e54b6f615520db30695836ec757929bd84008358415c21f809f5ecb64412812ebd84008338412c21f809d5ecb7741ad12abd86ac85d641bd122bd850583432797b0ce30b764b2f65fc2219c9a5ec302c12e524bd8464826b43db928bd85bd85c1a617b0eb3105ec5fcc12e53f3d841382dec198d373d85ad83a2c15b6261d1a1e4ccf62f160a2a919ec2b1c14893d3d91e0885725a7b0b5b046d83a2c3f160adb06dd838ec43393e3d861482a6417f9363d860083914148a1eb9191ec27e41281223d8600822441a2209409a1ec7ff43eb608db0bc587e2c14d60e3b0742826143f26179307118cf7616860a8291eec20f43f7a17fc96eec35f412e535dd84e58cb724bbb0801055482b6c3db60ddb074585e2c18960acb0b958212c65bb097106b885d4411a2321c9a6ec20043ffa0a8b056d836ec433a0a3b0bc5829ac130a0e85051c838e43f021f7905414b5761282355d875889576155a0c9c9caec3aa416b21f5906f448576180230c11b10825026cbb0c0106e087f0454bb092507468289244bb0ab907224f1763f26179306f1891763ffa0db305098384c40bb0a831fcec25cc3db6379d8bc585eea4f3b0aa9062c829641ad1339d869585cac11560e8b0bc58312c10761edb043d886763ffa0db30fc985e4c1bc63a9d85418304c12e5329d86cc82df2453b0a3b0bc5829aa593b0e8b043582612493b3f4d05414e27613423140944ec7ff41236171b1e8e83a2c3f160e39056d838ec15060a130bc94f47612360b1b074585e2c15b60a6b130e83212423b241d051d4f8761a1a0d8b068d4d8767b32091a930ec7ff410c63e0c950ec362c14b5321d86b4834c43f013c1d9caa82b6a583b1f5b0759890762f1616ba9c0ec2c641ab9281d85f18e50415a20c3b17f6c84e42f8937ed8516828824fdb0e3b0fc58236a57db16bb19f6c5e2c3eb523ed864282c8413092ded843a838926bdb0ae50722497b615520db3049a834d4166a1735065b85adc161e1f0f04d782ebc117e0cbf0bdf87efc3f522e0d121682e8c7a5a0def04b28ceb413aa3b6d86008200c7ada226d04544f5b6180217891536832a415120941171a820fc4cda0c5f0fb28a6424cdb0e7918468365254db0c010401889b6160e170704bd82dec1cf6081706fd8250414863ce504e187b0c14420c01073d8dfd2675b0e2104ea83ac44d5a1f65062f886b4155a32ac98d6c2a2c3f0121ad8bc487d24107e0e791fe649ab6695a0d6d04648cab611520a610583825ec2ff534ad86008200c59820cf104bd8341c102e1f7b052187c1c10ce1ec30454821843ed93d2d860083aa415ca319113888205c142e3a6904bd87dec10820b0707438d54411520eb106a485dc4505a0de89216c80b46399382d86bc8af42505b0b510fe8892d2405b3dcd14384ff3610020d950ff58206c1d160d8b04358262c53693dcd8583825ec2ff60eb10464826b414c131cd86008dd34532223749766c2004699a0d9512ec83a2c1496086b074283484102134cd840087ff42ef20b79054187e047e9b0ddb17a6c312c1095374d863287d9419ca0ae5062f87c7c1bde204d06bc8b9341cc63c250f8283a2c2ed62e189726c36745d69364d840087ff43f020a8b042583a2c18960a4b04358376c10220a83071c82612409b0c0104018a634160e088704bd833ec1cf6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe6b074587e2c1b761ebb171d825ca71771ffd071185c946e760985109d821aa6e771ffd06d982d0c6a760c530529884ec19760cb29a9dc7ff440ba0db29c9dc5e2c3db5293b86148a6cc17f9213b874585f6c12252e3b86298294c1965263b8ffe8e0ec15061f791bed488ee10020aa90f78827c42f9208f69c1dc7ff43e860cb2981dc22a46eea1f4904a04bf6e1d220d8e9bedc200415521f8106b4824e43f7a0ad306594b76e10020aa90ffe836cc4cb60d3516ad89d6c10760a3b1bb583a2c2f160903054587cec14d616bb04c283a1416721f430fc082de44b46080b065949d6e1b66179305058ba2c40563b611db14b56e10021ffd06d983534169a097f1ed585e4c14163b6310154996e10021ffd06d988aac3f66087318cd8e50417c6083b061d828ec1c760e8b06c585e2c3f160a5b053585c6c130a0d0d056c85b1469ba0d4d0ba682872633708010ffe8cc6c129a0d4d05a682edc157e0d7f064f8f6ac1b66179306058b6ac1552172b058d87d6c1a1a0dfd0b5a82ef410fa37ea998dc2aa43ffa0db31cb58ddac2f260c0b15f58261410d60a6b074585e2c1a560adb058d87d6c15060d0d06fe85f5c1b5e1faf04b7834bc2d6a0e1905de8dfae1ad20899046c8c82a57d70801055487ff415b2373d0541837f415b616db0f6d8376c10fa0e8b06c585e2c1896086b050d8246c1356172b042583a141a1a0d691ae987e0411420aa105cc4ddae10021ffd041d828ec1d16178b056d829ac15060ad904c24e5ae15521ffd04f187e4c10760c3b051d838ec1d160d8b0bc587e2c2f360e1b052d829ac2e361eed04c28343411860d39050e8306417693bab86a387f1c10f20d2491d5c392417313dab851d8b6ae2f160d9b1d95496ae3ffa0db3056d836ec12e62653145982c6c1686178b05358261265570e8b06dd48aae10021ffd06d98ccac62560d4d05a6822fc12fe097306dd83a2c13363b2b98a08acae1d220a7e9995c20043ffa0db3056c826bc1cde392b84c289c8c10d5312b8ffe836cc6e7a3b61111582a0c13c61f9314598dc8a44570db3056d87b6c1d16178b048d85eec4ca609729015c7f6c18d60c3b1a454df2e10020aa90659832ec157616bb0f5d83a2c1b16178b0fc582a2c1a56179b0bed8296c16360a3b07358dc843dda179304c283a141226172504bc834343f020e19060c827041839374b840082f2c2fd6288a95a5c25d42f29334b860083aa4195208a90544822242e9208c916c04c52e18020ea9040b8285c122e097b0fbd85bec160e0e87057d832a411521749046489e2c1bd1304b86a487ec43f313f8b873c82e525f170c01124683aa24f17170904a04ee2e1a5631c505954ce2e1552270b148587b2c7e160d0c92c5cb74410d5398b84bc87e0253170d9904898343412f239729745c2d6c3eb608db074585e2c3f1617db0535838ec69170e850bc985c941225288b848a834542d820d089f85c7e2c1b3208db06fe49c2e10020aa916e9825c413320d3106fe87e0416b6390b874582a2a52170aa90b8d87c6c3f160c4b0f658336c12e22a0b84cc837f264170e11060083aa42e220941073d85dec12f61f7b05c383a1c1bd20889117949fce11c23f929df9c99cc12d92bf387458cfce1cb60b7c91f9c362c12b60b7c96f9c20043e821f3892f9c24541a2a16c10f9c4c7ce1d520ca9058385c1c12f60b7b064385e1c1bd222f38fe887c6279e70c6b05358362c2f160e1b058d8c74a61e70801074287d0419092f73861a832cc2fbe0cbb0b5d83a2c2f160d2b058d8dc84136a0d0c9cb9cd74c3f01297391a28c7f262e70e3d16d182aca7ce7099b05ad821b44ce717ed0bfe4e9ce15421f809539c7e6464e716c904a0489ce14c209409e39c29242f292c7391f68200268e70b950b9f491ce1d160d2a9c39cfecc127209850ba0838527f6708010fc08bb3416f20d3906424aece139a0a8299d9c25ec526523b38464825027b6735630ffe4b6ce2e220e1104a0496ce105217fd14d9ccfb4145531b38f888244412813eb38504838525d671fcd040e4dace3eaa0801055487ff42db209d904d7839bc1ad209750fc48365251672653130e8fb9241670c01040185d941c8a0a450f7c85be462053333851682502466709750fc485e525a670b7b067d83a9c3e4e21329499c2c9c154e213384f2831527c670c01064882c4412812633860082c1c110e349304bd833ec185a0e7b0b638319c19da0e4504d6836e412812fd3873d85dec4fa7097b0fbd82c1c1d0e2cb51ee9caaf41d512dd38fa8835c26ba70a39049c82ed273a70b7b05434a74e1b2a090e98e9c2ed41a1921d3846c8c0927da73653070e4bb4e413236d394088b20a4da70a3506b185fba55a71ed7051a820da45a72e631fa9822242eb20ca904438d24c19f616b91e294fd4e1d523d5306f4823242df209ad0bd88356465593d5387548b98c59060de90b63835642e92271290a9ca2f4194d3e53847b836441bed3653950e830ea4ca70aa906d9824d41a6a0d0c9129c379419293c538b638391258a7176515894d14e74d227109229c23e41b293853840082614190a0b211fc9c37843f012f93860083aa417e217f10f94833da67270c0107548200c3e9a08cd0bdb8263c2d7e0e7f0bbf833b41c7a17a7063382f3c12f60cfb046c8321c110e3d609a49c200c160e088704bd833ec102e16c7052187be414892713867d8221c11512b13857c8291266270ea9040b8305c142e097b05bd87dec1c0e0a4707438c38c1bd216c90fcc4984e7dc608029d09c222c19e52a13860083aa41cf60c8704a0837a417a20989041288f6414412013860083aa4100608c70663825ec16f60e7b06438205c1bf6094106f48290c17a20e2d13dc4878e13220a6e9f71c231c3d8e097b0b7d8205c14ce0a430616833b279c70e451f9e8209269c70d0717d187dec3df2233c9871ce5743fa217709fb1c22641bd12f638bfd829826ec70b7b052387e6276c7212304b94ad8e12f609e699b1c200c14862e4310318205a6ac70a630fd182a0a72c7) (ReplayFast.packedGroup 6 0x9409d17c3aa4190e0c470fcc837a2785f0ea9064382a9c1bd20cf504aa4a0be57e6083a9817ce1dc12e5202f84638331c12f60b7b05938329c1bca248e99e7c28241c120ad29ee7c7bb418392dcf8f9c85c526b9f179317678e73e10fa0dfc94e7c38f45fc23bb690e7c3864457a2efc9767c36cc18160b7c9367c200418520a290f908e4da459f360706d94f33e619e0c29199e85b2a499f0e911c67cc80c3e9d28cf8bf1837ca619f179d04b84833e1a560b2b07458362c15960b5b041d8256c12e20d7105fe85ff43fda307705c94a53e4a6e0bfc98a7cf6cc15b616db0f6d8bfdc1d160d8b0bc58372c1056099b05ad83a6c2e5617bb0bfe8963c10fa08010554835a415320c290fe482b5416120a010f6087cb418d9258f8554836cc47ba3abc98c7c2a443d9d218f84b1831ba7d1f097f057f8ed84783a3db29d47c21f42ff92a8f861782a441c3d228f854887b5a791f0e2f054882d3a691f31b306004923e2f6a0cb9044a4a23e185231fd054c835a27e1f09651f5b4bc3e1d660c2904dd8312c12552b0f96d983002661f08ad057648c3e18020ea9052882544186e1737071b82394197217b51e714b83e11520ca90ba4823245f152a0f860083aa411520ca9064487c247d79240f990183a44103d280f86d985fcc3e620b9511d54bfde15b61edb074585e2c16b6172b1d9148fde10021ffd056c87b645c3125f785448222469f929f7840082aa43ffa0d8105c087bc413e20a8304148fd0c15b522f785838221c12f60cfb073d85b1c6c7928f7870985dd4121520f79cb18e2d27eef0e070683825ec3ef60e7b040b82b1c4165237798bb8f5de10760e3b171183a2c3f16087d109b4c5de1b661f930bc98278c6dae0c1304b9836ec2f760e8b0bc5834ec19761edb10884e1de47e60bba943bc34f42f9d30778554836cc1816099905be4dede12da0d430fc94eede3ffa2bb79cbd83a2c10760cbb0fc985e4c13660eb304a18308c6dad21b78511839b27d6f373d05fe8e5ec42f60e8b1efd8c4aa656f0db306dd89e0c2eea09729a5bc32e43e2924b78745834ac1ad128b78ffe836cc79ae1f930bc98278c3fda0d71190382b2a666f0aa9066889c2c1ad12d3784558c7f41ad1253784cc825c2726f0cc10fc04a4de1b6634bd05fe484de11b6327c9f1bc7bb4724d2e37840082aa44bba203710ce836ec2f76087b074585e2c18960acb05c5822ac65b92037840082aa41076093b07458312c15160d2b1aee48f5e2dc239fc9eebc7ff41b661f930bc98cc8c6dae0c130511825cc65563e729b6bc7ff41b660a831a9d82b6c18163d429e6bc20041552083b049d83a2c18960a8b06958272c418d2f5790a987c526eaf0c0b06fe49d5e155a0eb115604ad5e1802080306ec82f642fb209f705d7821bc1ade0d83046c8d15c16c6261d053787b6c2e7a178b17a385cac4f392c5784f18ea7268af0d3d075482ecc57ce0a6f06728825c3f2617931de38cc8c3dc60813122e87f443e5e2e1705d885e9416e23a7104938349c12f60b7b0b7d87f1c150e0967072b8339c184a0de904f682a7418ea08fd06794825e10021ffd041d828ec1d16178b054582b6c14d60d9b1bbd83a145ff60a830fbc82c8c3f020dcd18a04b85e1d521f930bc98cc8c3dc60813122e87cbc176217a51d388249c12f60b7b058387f1c150e0c2506f482a3453292be78fd68ff1c16a20801055487ff419ca0e91042e87f447b4e25670fc9820ec18760a3b07458362c2f160a8b0695835ac11d6179b056d8296c14d60d450f76828741c3a087d06b48fc9c150608c30be68d59e58e61f8092b3c7ff413c63ea706dd82eec2f761fbb07458362c2f161f8b04358226c18b6083b067587b6c16d6085b0bc982a0c1a8a1eed07118304c7e4e30f31a0187f3418393da7875487f1c104e097b05bd8321c120e388690d3cfb4c3f253ea786d982ecc3dc60c2504b982a3418ea0bf306798295c1aae097b0b7d8381c160e0d8715a04fc9e1d52089906f48321c12f60e070678824c417621f2f050982dd419493927855487ff41b66302704f182a0c12e60c130bc9830ec1b160a5b060e821f476f60d690fba8a09e2fa6090a9813c7e4c6ca60a1c9fe3c224c19ca0e91042e8f11a778f0ea905d987e4c2f261ee304f18204c48ba2a5d0f9787f1c144e0b6504bd833ec190e0e27052b8211c174a0b0d057a85bd41bd20cf30444829f43e3120c786b88c21c12e12f47844982e8c16c60e6304318987414de0adb0f6d83a2c2f16091b062d85cac3f3608d9067283a4410ba1eed1b4385b347f0e3c4785788241c16f6082706cb8209454ba0c750ff14fe1e15520ea905a887f44143a0c1d0f71821f46a760d69044c87dd41bd20d0d064385ad412f61fc706124da1e1d5216ed1fe085e9c10ce1fd104bd87dec190e0d071c43c37a4510f0db106784c21e5ba60cd1190e4fc1e15b60e8b05654dc1e10ea0889063e87c62560f25990b8a4cc1e580e23078fbe837a27a0f0803044987db42dda08a30b618338a620f0bb3052b87d5c74252e0796a88f74a6c0f0e0b147d4981e115a1f9d0fb64a81e1c460a829903c3a2c15b60dbb1d4e4b01e18020ea9073d8321c188e09411825837a27ff7174914464bfee10760a3b074585e2c15160a6b06cd8dbea7bf71ffd0435820ec4bf70e85071185e4a53f71ffd13ce8a30c1a560e23143d4dbee70a60e85040087ff4167208c31c4e87e0259f70a1718a587dec1d0e3dd2947dcca74155130fb84b6839b4134209c10fc04ddee4fe6080093bdc36ec76f70aa906d9825cc5b7a0c0b070583864508a17929cbdc2ff442f62efc98bdc270412d9217b86d98302c3fe61793108e83aca74f717110bb84a9ee10060bb304a982d4c2eb92c7b99a58d1ee74fa1f6c923dc5c4470b1387b8fad85ff250f70e8b043583a1240f708ad0fb64feee1d160a8b14de4deee12f61fc693ddc5d1c1c4e0d0504324ceee3ffa0b4304c2896ac6b770e8b0435496ee10021ffd06d98baec15b2176f1c954baee3ffa0db31c5d83a1410d6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdfd04be822b410ba73a0a0b0c2ef472820b9f043a8c7ca9cc30aa921d0826a4d4c248a1061787b54be016a6185548275419665f01065d85aec185e0e8b0bc582a2c3fd61f5b051d8ddec17fa17930f7f825f415320813046c8ad2c115a085d0b9f87f54596a0b070443825ec19f60e670bb38319ce7431f1d0fb6820b413d943a184ea97682fb430be93c005768615520cb3065d85aec1d16178b069587d6c751e0d68b4d0c200415520cbb055d85aec3d760e8b06c585e2c3f160a8b0bed8386c16361f5b051d839ac17fa179304c28a62c1d0942a185358366cb943098507429328661f60800ba50c2aa4197616bb074585e2c1a56532106b45228611660cbb074582a2c6ef60b3d0f7f57c8654fa2cb4b790c200414560a6b0514830a4130a0e850b608e9cad6430aa9041582d6c7c795321855482c6c3eb60a3b0bfe85e4c3f260e1912dd83432ca430a713910514861c7a0cb30617832ec2d761fd5074585e2c2e7e1feb0bed828ec2f26462104ba8fe2c1225462197b9839d412255a218443833ec18ce261eb910c2fa46b7d5221871e830bac4430e1f3540830bc146a2a8f226082f74ff8250211ee983a1c3ef60a171388830f43dfd5021861e87bfc8043314b13885ff06ed821fdd19a58c52c160e088704bd833ec1cf616c705728300415520e450522820e414f253410bef85b5419660cbb055d83a2c1b161feb05e585fac122a0b1504fa87fa41a120b9506a08c8f42e7d76c184268f74c190e0e871731825ec3ef60b9f046385dec142e0e450522820e4a68217df0f5a85b546b320cb2a260d09048282734104268f74c190e0e871731825ec3ef60b9f046385dec142e0e450522820e4a68217df0f5a85b545b317341a1a0822caa6830c011e8a8200a86830cbb0b5d87aec1d16178b0fc582a6c3eb60a3b05cd85ff43f267581057293604e4816141842e8f4f2828308d9045985aec3d76178b0fc587d6c14760b9b0bfe87e4c15ca40413920c7bfc10ba0b3d1e9e50906bf0208d9045985aec3d76178b0fc587d6c14760b9b0bfe87e4c80821eff138882cf4629540418bf6825b2ff030b210fc057e0611660cbb0b5d87aec1d16178b0fc582a6c3eb60a3b05cd85ff43f26758126c087bfc4e220b3d167d536062fda086cbac0c2004ab0317210f965960618020ea9138885cf4102e0a17048b825ec3ef616fb058383a1c15f63dd306f4822a419520d491bfa5ea0660760c00ad40c8f5c10016a8186ea93804be01728186b889b3c619d628185549920417fa293b046d832643f161ecb18675920615520a9904cc8f33ab1031f2d07365a2061d160d8b05ad820ec12b628ff05fe5fc06468a0800af80c200415520e3d06598c5cc197616bb04dd83a2c2f160c4b0545834ac1ad608eb0bed82c6c1476092b1b9085e4c3f260d99054c8266412260d0d0614820a42e821f81059087c94158a0d44a700c2aa413520be905389e004147a620104d95a80610020c2904b683a84622162018400832ec2d7609bb074585e2c18960a8b0fad824ac52e578018ffe836cc6b7e0ba311ff8314c14a617b3071e83754697e09b293ffc317461fd3bff857a87bd43e260e9c91ffc36cc10fa0e3d06ea85ff45c460b5b0fad85e4c1d16178b06dd85aec61793aff8bf983aca55ff086b053583a2c2f160e5b0fad828ec1bfa28ff976785e4a61ff0c010572826444e220817050b8245c12f61f7b0b7d8381c1d0e0afb1cae82bc46f82227e98bfc20b440f5217f94c18869a7cff0c01067282bc419e20bd1153fc32c41281327f992f83aa244ff17d104a04f1fe587e0ea8963fc20043ffa0ad904ec8340411020e2f041a822bc141209b5070a85fac1b160e4b061585d6c7bdd35bf8ffe836cc48be1f551c5f8314c14a617b31e5f4dafe180208031af682914657f16b9055c8d452797f0e3d05598d2fe62e62bf3065d4e2fe417e2f3f049e831ba417f2fdf189f8bcfe1b660e3d199f8ecfe16b6229f13914ccfe1c7a219f1d374f4fe18020ea9042e8987c56be36de949fc5f4464e5313f875485f5c3dee0daf04b7831bc1c5e09910572821744c3e2c3f8bd38219c12f61f7b06438341c1bd2395d14434bf7e10021ffd0b828bb7c15b216d91cef87d6c2f160a6b12efc358c190939df95b7838f41ac6217b05fe4fb7e3eca1f12976fc38f4763d36df8bd38219c12f61f7b06438311c1cce17670683837a472ba1f7d06d88227419e21f7104f687c342fa22a7295afc3aa41cf60d7b0bbd825ec16f61f7b0bd387d9c1d0e0d670bb6837a4105a1f7d06d8827b41139325f864385d9c1bd20db10fbe8227248bf0db3198f85ecc40bd305f8fe58252240bf08010ffe838f41baa219f056c85b641a02088118cf8358c190a217b05358cfb417f9319f96f78ea3a433f0aa906d988a7c17fa17fd1ddb8382c1c323324914fc36cc16b61f5b046d83a2c2f161f8b056d85aec1c762fe1075985fcc2f253b1f86b189cbc7e1d331f8ffe836cc6dde17051c0f8314c14a60e3d06ea82acc2d762e1f8bc5821f470f5261f842e8cc3a743f0c5d167e4a87e2f4e0a6704bd85bec1cf608170f638d6ba703f0db3071e837544ede08010680822045bde2efd07458292c10563def86088c7f25bdf0b5b0fad83a2c2f1617cb04a5828ac12920c1106144dbbe10021ffd1137837541c7a376f056c85b641c5e24ef86b18321410d60a6b074585e2c3eb6397a9bb7c36cc4edf3a6f1db7c9c8c16b52b6f840087ff474de0ad90b6c838bc1c7a0dd506b18e5ec6b760c849f37c362c12b628fa9b37c3a2c4cdf0e5b17674e9be1b660dd51fce8a73a44df1ffd06d98220c18a60a53070f838f41baa0ab3065d85aec13760e8b0bc58312c15161f5b04958eef463f935af86008200c15ca35ed18d7c29141bf209f918814babe1b7617bb074585e2c17d609eb1f1148abe1b66097306dd85eec1d16178b041d87b6c4c3a3dfb0fc98ceec6a75272f9dde82a2c1316084b07458362c18960b5b041d8256c1bb6261d1ae7484be18020b8504fc82a541712) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4b054587b2c1c760cdb2d4087e4c2ffa1fed06b859326147a17e1056a8994c12360b1b0b8d83a2c2f161f8b0545828ac3d967280a7a4de4243d9e0e591cae83674de1208c7066382b1c12f60b7b0fbd839ec188e0e27059382a9c102e0a5706fd8209c194e0d1706cb8341c1b4e4c89053283994141a0c5f0f8f823d415f220f7071e9b6242f6a0cb907269a124e493080305d98224c14866b8906008200c17a21fd139c482504785e0ab1055188162d0930c01075482ecc185a09d305e182a542de60b8906c4833cc12820de9058582ac415921f98b5c4c34942de61fe2b9c4c30041d520bd10fe88250415920de8b6c4c2004180209e514998215417a617892f4483acc197609bb07458312c1516092b354457a2610020c0117f082b6c1bb60e8b0625820ac10966a898614820a4181217410fc08388412820ab905e88dfb299130e3d3a44de2241baa2fe11b0e8994af1131ffd06ea8994c69ca0b1b0b8d85e2c3f1616bb071d8df22de130e45162982914d5e20839062f829e413f20df9066f8299479b20ad5132987c7c12360d1b07458362cc7e21f6b06f183712f2133dd306ce9782414ca0e65062f87c7c58a60b3d14f057826b4120e7b04bd8231c148a6af1066f9082490115a09a5049a826be4216c6a504c29146c7a0cdf2ef89082612b26808be04c300410060c870743825ec3ef608c70bbd8285c635e0e44b404c29e45e8548098401977c41cf60afb04bd85bec118e091716298291418be0a7906fc8290c1c8663f107458246c2daa2652b1f8c7ff415b63c251de8577c63ffa16d513298246c1a36171b07458362c3f160adb0bf5838ec5fc21793059e9ea04110e0cfb0b638391458a60839062f82454142626f0b578c200c1c8a0a451b1e826e41bf228d8be78dfc04b50221d30f67533c63ffa176504728317c3e3e0a1306f182a0ad1e30dd50759523c61baa09b2b878c2cf450ed50f1944782aa2c1e30aa906d99a244eee2096904d795c42eee36d91368897d448ee309d524b85edc63d920940adb8c3ac419396b71858385c1c12f60b7b05938329c44a57d718f7183892bae32bbd06d95b5c67ba6175905439ac4490e20b7b069485fe43ff60a60a4b8c2aa46e7a7ad13268835a43ffa4c310ffe8300c7bf60e8b393882bf4455e1f7531388304c2f25727196de837f2a4e30c131413589c63ffa083b051d8ddac1d16178b0609831ec14d6090b069183a12b0e317b905105a1c61d162dbca438c30045b020ea8a838c300410067cb10556832b48b621f591cae8f1fc190e0e8704c3825ec3ef60cfb070387f1c2ef617c704a082f44145a08f10b768ebf4138626c2a2d8c30041d52089325e892ac41bd21fd105788381c120e097b05bd839ec1bf609410516826246d0e0a210bdc8338a95630c873518825ec17a20e0705785f2c618020803044992cc43eb2395d1e3f8321c150e0e8704c387db415da097b05bd87dec19f60c2d051687c5c3ece177b05b38338c128217230758968c296634bd1369887db410ce3c7f0fbd87f4477316d31860083aa4100608930616828b4d4620de90fe882bc41c0e0d0704bd87dec1cf60e670bb38219c12820aed07588338c2e465a3184f683272d4630c01064383a1c12f61f7b070385dec85a20cf0b618c38f413ad4c31989587dd41afa396b05418afac593a0adab418ceeac3e3209f30ff1540c618020803054383a1c16f61f7b0ffd85dec142e094105218232415620805053052f461d521f17064b825ec3ef60c8706839b7461bd21fd105785d74618020e7b0bfd8250411920eb105305a74618020e7b04f382504119209dca0e8c217415e17ed187548381c120e097b05bd8321c104e305906f45eb4669ba0e8b041d8e50295a3092d05105cb4619e20af106e890b461d620940be68c3a2c656d5cd18597829741bda2b56ba68c30e4eea20984b268c34ac11560e8b0625820ec10f617933bc887e4ac1a30ce53fa8503461c7a174ebfa8c7f4410495f518554826a413aa4b50bba8c21ac14d60e8b0bc582b6c1b760a3b10ce52d466e7a0a5d382885e2c17160a6b0f6d85cec2d7609850742969443f26083b071d83a2c3f160dbb0b8d821f41bfa1ffd06d9825cc3fe60e0b0686826d419661f4305695694610021ffd05a182a0c1a463dfb071187de41d1617930fc0834ac2f360c3b0560827041b160a5b131d8f73ae0a30b1b06ad828ec2f7617930fc99de441d166390bbc8c7ff41b66086b1efd826141686539105058302c57d5539184b9836cac7237d911767837f2fb230aa910e7836cadb2308010ffe82b642db209d9073782204150a086b053583a2c2f161f4b0be5834ac1d561feb0b6587d6c147617930fc982aa413aa0e3d3148826a4a523087d157f58a4615520db306b49924466562dbd05058384c501d64918554835c4619e1fed15055a24610021ffd378882b642db209af07379d84415096f1186d99b4448e225711843982754aa21471184ea93042f62317231aae56c4614623706b588c321c1d0e097b0fbd82c1c2ef6223d0f945744610763dd6b688ced8413aa373cba88cf74cf50155118ffe8994c12360b1b0b8d83a2c2f161f8b056d896ac14d60e3b12fd82a0adc2317072708c2dec2dcd76118435829ac1d16178b06dd87d6c147629370bc95c8463ffa1f5b046d85e2c3f160d9b071d8deda98230db31b9e85ff417fa277b115783a2c18163410a408c7ff41b661f0304418214c18a60a530729831cc14e6177705278253c11de087f047f85ffc1a0617b33110953848bc20bdd055482754196674a104d49a6828bc359e104ea8df2ab3c30aa904d49878413aa69a1065958786a44209d50659830f48a4216bb0f7f85e2c3eb60a3b0bc98204c11b20e9119a582c1c110e097b067d8321c1cce1767063399582a9c30e61273082f741c7a09d50659830f4185e4521065d85aec3dfe0e8b0bc5834ac1cb61f5b051d85e4c102608d919a582c1c110e097b067d8321c1cce17670633995846e420b7d1ce7595861d52089906f48222482c2) (ReplayFast.packedGroup 6 0x17e90414584161b664805074585f2c1b7609730554836cc1c160c0b0686825241636171b0f8d85e2c3f160c4b04a5828ac3d960e3b066d82e4c2ffa1fed040c835c410520a10a402c2aa41b660a4b0565820ac12360b5b068685ff41c160819050c835c412e60a1105dd820a4e7f30d8b182f54fe63ffa0db3054187b6c2f1617bb10cf825caebf30aa90ffe836cce3f216df054187b6c53862ff6b8fcc2004d1f254f917fb82ff45fc20b5b046d82edc16020c810bf791ce41d161f8b3e048d0043d96628118678373c16623dd3072f9a82458a554f985548b6f41d1677391067835a2d1f3080105549e5e4c6f20d692bbc8b6f41afa0e8b1a9d8292ccaf1577984008bfdc17fa2fe10fad82c041902178b04a582842c6f30801069585cac1d16178b052587b6c5fc26579858083204142179798554836cc19c20961313c835a468020b2b045583a2c1b160c4b04158246c16b60cbb0fe5821ec17fa7eb90686949e61c160972b13cdd1e4ff7217ef17f08d4ec1afa2ff6ba3cdc1e417fa0b5b066d83a2c18960dbb0f8d946e2e0f30aa906cc981e61a1a6871048d5fee613ea1eb52b5c8bfdc17fa2fe105ad87d6c1d16178b0bd5828ac19f22783072f823d415f22c530463825ec164e0aa714998279417a6085518b985e24142a0828a8dcc36cc1a1a41b98fba825cafd730db304b9825243fe676b9b25c820a2ad730aa906d98366415320d7d04b98b6f417760e8b06c5820ac12360cbb045d820a41a1a0c33325cc2854156544b9840c85ff2f1733dd319a58bf4c91730cc90443833ec2d8e0a450722827e41bf26c2904a05dce615520acb05ad8a53a8e730963053f5ece61c5e099110c75ace63dfe0991070f5cce618020ea905d98224c19fa39633e048b14c72ba08c7066382b1c12f60b7b0fbd839ec164e0aa714998209c1b4e0cd704f282154e712177106d0826c412820de9055c821d41a4a0e4d068585bcc19157c39846c98502b87325f304005b0e61552087d1a9d835f41ad164398554836cc12d20935069a82cd42e6a0cb70b5b82c3c135e08bf0bdf87ea410e60cdf0b6a96d64c7b2096306b187afc1bde0991209458f6681b258d92fcc87b3ce9b208d922ec87afc1d2278d8a2ecc7ff4187a5e99396c8ddec8542178b051d85e4cd5b20e8b056d82a0c18460a230759839b43d761f8b05cd5ab6610d6099b2e505cb663ffa0a8b042583a2c1896083b065d8376c46c974d985ce87afc1d2208d93c6cc5cf4c28158d986f7904a4c1b20b9d04c887afac1b3709918c75036614ca0965062f837bc11ea0af9209483984631e0e3d3a3456d6610060ba306ce9ae6414f20ca33aac8299412ca0c5f057c837baeab36519384c87b3c9cb20def057c8317c82b22711040b89f4c142d41598f5f830f4f0520859374c5396618020ea904018224c2e0a263504e187b0c11b22d75057187c5c112e0c9704bd82dec3ef60e7b064385d1c102e0dfb06838e1d4128209051e728e9ec13622561051057e661cb20e3d13298246c16360e8b0bc582a2cb7333bbd37905ae663ffa6a190446823d418be0a65328c9c2643d9e42990f5f830f4dd3250991c1697a6415062e3906ed825e41896331104258ddeabd330d3915cc5ba661bde30252ad4825644ca67829048d82c6c1d16178b05458366cf9e24ca0a14cd22641bde2711040b8285c122e097b0fbd85bec160e0e87057d9d6a2913350992f8c5c2661cb24c88a84cc25644ca660f11fdd8246abe332fd3368c825ec190e0b2705538279486320e550fa4934641a0e1f7b0f839d6a2863308030f9197466167a25ecb68cc2c1c59694d1986008250479ca41d0b28cc3984a2325fa906f7983c41cb20e910f67544663d7e0c3d333487b3c631e080304498ac3c1cf6097b0f8b82b8c1d0616e2b50cc200c1126466906f78259490320e613078839643d9e0e9115879c5a41cf60e832c0cc25ec3e2e0ae2a40cc200cf1d24be91329983c412360e8b05458a6f4777a1ecf046c9d7a4167a1f2319d68edb297d30803042c8396412b21ecf3af487c8cbdd20bdd12f65d7a65266097b0583907a4eb520a87074382dec3ef60ea70b93884ca83d30d7b1699823eabdd31ffd040182f4c3e460eb3131a832ec2d760e43074585e2c15b60a3b054185e4c102630b505098381c18be097b05d88389c10c978e9860083aa4100608930f5f830f4ccd21ecf373482164e2d20e8304e187b0c15c61f17044b82a5c12f60b7b067d839ec190e0b270553837ec110e09e5171a8215416921f490494837a412820dd105105c5a6100608930b71898d43e2e1f2319d95b9a64ca660f1048d8e42c6ef56669872c9d2228cd3170521349c2a4e6524fa9042c8f74c99121ecea134c3984bf521ebf061e8c63ce8d30e591a47835ec11f60b7b067d83a9c3e4e09e5062a8215417a61789178757ea64e2230d91f1953ea6e15273292d5487e14107255a913888205c122e097b0b7d82c1c15f675a90f67839641c7a7888bad4c5cf4f50155a98f5f8c094187a09591c8a8ae644ca6091b068d82c6c2e360e8b06c585e2c3f160adb059d85aec1c7621110bc956aa61006089304638271c12f61efb059382a9c102e2933074b827944e221f23042a8238c1c8634e5066487b3ae1530a6507328359418be1f1f047a82be4e652395d181299ca63ec627110bb18205c4772097b10485cca610060893064382a1c1d0e097b05bd87dec118e1f17075385c9c142e1f8504f289c4413860c550f918238a82537c0927a487afc173a63c9053c827e415f20c5f0532948a43d9e0e59051e9d222a4533dd31812825649f927829066f5b0a61802080306dc87f041486333105945e0a6187a09630b6a8994c12360b1b074585e2cc7e216bb0469826ca9f930c01117b9abc4118e097b073d82504187a74890f6783224839163c985228231c2d8e097b067d839ec110e395d1812825641aca7ec9061e9d2243d9e0cc9074482ca283930cc905945fb2619be64c90f679ea0417ba16d504b18994c1236171b0f8d83a2c3f16))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46d4a65ac2e8cb16974b586d9831942eca179315de85cbab16b6f3506ea83acc1b66573504b985fccdfaa763506085bcd61b660d653d9a85e4aae6b0a71359a836ccf66b53910bf99a3c2d66b0aa906d99bf542f260c11053282fd4101a0a0d04b98242c13661fd33f1a835a43e62758105cc821b41b921ecd070a82b4afc6b0aa904d482524679e25b2bb1ad70d417fa0b5b0fad8236c1d16178b0fc582a6c1b360e3b04c985fb4a0695c3586d98db0c1d16083b065d8264c1d663e730ff99d60412e62123074d540d6eb02086cb01ac20043ffa0d4d05a6821b2dfab0dd53bea53f56ca420d68bbeadb294cbca4c15378a9af5414fe7d14b5ead4f5419b2086f2e8a54f56f5aa0ba30bc98319414ca096538ea85f5c3dee0daf0fd7825bc3ede70952b6a85cbae3ab5d1504a682edc1d1e0abf06bf87dfc2fde0e5f2b6ad7ea4b62a2710a36ace57419e17ad5840087ff414e2745504a68320c176e0e8f055f835fc3efe0c81070182c0c96aa17ef04c892354115a4354a46ac2aa416b61f5b074585e2c1a560a2b06149ed54147e1f8906b4822b4a6a97b558bea8a87cd6ab093d130f52d5612ca0d630bc954d5617d2093d1e9f50d5615520db30bfe82ff484aa0a290614943c415320d2b05958ee2c1d160d8b0ff98382c12360d3b0fe587eac10360eb30559825241ac60e5d056982854102a0d0d05ca8299411f14255841583a2c127a3d3f05f48b6f2e8ab08010ffe906542ffa0bfd2e8a85b6413b217d70f7b836bc3f5e096f0fb782204e12a085d04c8976541852082b0745822b41a561feb043e8daccd92a17d505575765615520a990554821f41ad20b2b39fc9e6561b660b2b1dc58362c3fe60e0b040d82e52832b0b5b0745834ac3fd65d150beb87bdc1b5e1faf04b787dbce12a170504c882174115a6c950bea8b1fc89296c95849e8f4fc15da0be9150f912566d660aaebc4ac300415da16ed04d68cccae12b08010ffe82b642db20e2f04b282212de2b086b0535839ac1d16178b0fc5834acff495b15840b8285c12f61f7b070383a1c862b395d1f9a5f45618de5d158ffe836ccbc2a0b5b074582b6c1b762fe126f28264c13660943288ac2a0c2fa60972a08add794c02a2ff6af0ac2aa417fa561504d490d92ac2b0db3290a943c410560e8b056d8bbf43fe64de4a90ac36cc2e563b8b0bc587fcc3db64de4a60ac32ec48e66fa4aa0ac36cc16b61f5b074585e2c1b7616bb04b987fcc1d65601584b29d7946e7a0adb0f6d83a2c2f16082b0b95943c28fcb0aed1e9f85e9c10ce4be58fac825ec3ef6275721f2c39ec1a0e094106e882bc29bcb2fe107595d79612ca261d307859796100268e5069582cac2e560e8b06c585e2c1056099b05ad9ac843f96081b05c5828a4185255650bfe82ff4f9ca566504b6839b43d820ea10fc05f39610021ffd06d985b6413b208811a018382c3fe60b9504a45a39610021ffd06d99be94e0ca55652cb2822042e067d6529b28258c1d661ff339b28edbca1e16b65995582d6a96cb09652e525cd965c3e0a2aa9b2c2aa41ad24365b4389ac82facb0bfd05ad83a2c153609632c405559610021ffd06a682d3418d95965ab32825b41cda0993133982d6c3eb60e8b0bc582a2c14566a00bb32d9994accb1fa318a7599963ffa0db304b6839b414466c6506058244c2fb60e8b041582d6ca1e16c65840087ff417fa2ff7149d82d6c15060ea1074582f346359706586cd82e6c2f161f8b3fd2c7d6c1c5648a4b7d2c5aec1376178b062587d6c125648a4bdd2c300410ba3f351b4389d5c1c0e0a2d1e3e50e964582261ebed2c30047eee2e631b698231c12f60e7b123d82504156216f90bb88c38c7eb21fc51d385069610020b41046082872dd4b0e87173187dec142e2710b352cddecf94946a5917b9abc4f81208c71ff08a83ae54b08c70bbd8285c4e2220b2be52c2e74b94b0b6330785b29610760a3b071d83a2c2f161f8b0695828ac11b648a5a87882ff2e14b7f0128785429616c6377b215050296155209a93ed057c96176230e2b792c2174a0e14f25840087ce45be6317ab392c30045fa648b9165a56c9610020aa90ffe826042f221f9105418fc1c1ce15d258ffe825fc76c23c1d0541554961802708505ee838f43fba0b330b999b8942e6e1eef04ef82b3cf81278b8b712c36cc988a474538e2988943d6a097306dd83a2c1b960dab05f591512c44b0aa93be283a2c1a5616eb056d835a43dca2fe11ba582edc2fde473906e78362cf8123dd319a58346c4c660d0d05ba8397aef8b0801055487ff414960acb06e582fac12360b5b0686837f468060e991867839c416820d0905088345419021ee50541837ac3f1609dab8e2c2aa41b667c85074582b2c1b960dab05f58246c107652c5068687dd414160d6905c982f8c9a8952c58400827d43d6a78c50f72993145ba61f410ba082c52c98b0d090f9c82c52f18b1eeb06f58362c3f160a7b04ed8242c5fc20e1305db85fbc8e720dcf064f88b4c1cbd474585549b9143d6a2dbd074582b2c1b960dab05f5915141afa0d6926a2c5cacc6f2178b16e9985128a8b080106d9825cc6a7617bb058085e2cc28b0d090f9c827ac3dca0b14b722c2aa4b88a4a45074585bac67e61ee506cc8f8746e954a4585548246c1a1a0d9906b48f9bc16555c4586d98382cc0f14c458554836cc135209b524c282bf4970a0e0b06868246c1a360b1b0b8d83a2c1b16178b0fc582b6c15560bab0bf58252c3d96758517f052e163ffa33f307458292c15960cab06d582fac61f27585840082aa416020c8111fe85fa411a22dcea4c2d2a147346080105548292c15960dab05f582d6c1bfa0819050c85c541ae20e7131428b7ca950b7c85074582d6c739d62858b9c8248414217c85856d831ec5fc20bb70bf791ce41b9e7c091ee98cd2c4c6628f7072f5c21610020aa93afc826a4a7f20b01064085b7c136a610505fe82d6c3eb608db066d83a2c2f161f8b062587d2c2f960dbb051587b2c3e360d0d29c885dd4116209491867839c4aef2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd5043c824fcbe3a0eb10bb8838c4118a749d06f487df4d13a331305215d276130e5031067d8357c2f8e0e7926d65a27610061f7d18258391c3ef6080705f39dbb2be3b0c0104a0921c41af60db10fbe8dd8a8e3b0c01040185eb4175a38d8a58ec30041cf6590d22f658c761cc260f112075f476cb9a751d0730983c4499d751d86008200c983a0dd90bec87f5c13ee17af06778360c2e9e092f046c983c48c3a0caf061a83a24b4420ca8a30ec200419aa6c1d3ba88edf417c60c39163987e0411820b413c765b07657ce0b2ea60ec30041d52701d05288394413ae08d9042e90e943ee1701d84019a4b491da084306a78247c145e60f1046c8987c8c1a0d550b8682a34f3596bed85d982ef414fa0dfd0679825f4146656f4aef6c30041d520941046485ca411123306a2f6c30041d520803073d85fec190e09e7040b825041bd20a430fd887df4eddb0a61075183772cddb08c9260651bb63ffa0bb30f8c82d44f1da1ee304f182a0c6a760adb05f987f4c1d160cf3065d837cc3ea60cb2bc76c7e4c604e2983041d523b610020aa92cb682f3c3e9e764d3078833943eca08cf06678edf472820be3343682dd410760c3b04d483a2c1b160eab0bcd8296c3dda41a50fc0834841242796d96de82e62b2db0c0107548200c11b25d2d3c3687d34119a0acd0676821742f4e1fa70633825ec16f60cfb064385b9c110e746d05c68339419520a9f04448fd8cd0d9746d87548ff0478fe0d191c0e5e1b6ca5a432cac36c2f44b0e1686d85548ce7472820be306b4820ec10fa1ed110bf5beb6eea20c39163992eb2af5b0bb3044987f44d0617bad86e183892b75b7751061c83212975b08011ca082f8c18721eb51b26830ec16822feca6d6c7d14184a1ee30fc99f344107579ad860082aa41d5217a70fd38319c12f60b7b067d839ec190e0dfb0bc38221ce15a09410710826b4119217290444837a411320cb12dba8e8bc14f2097d06fe821f41ad20d2b07458292c10d630f304085c2b610020ea906a0828b4151217290ba4837a417d20dd1051087c6410720bbd3486837f43f022c733438821aa865b0c01042e9d032ba5b0c01075482fc42fe25a210b94594b6171a5c4d3c96d183410ba6ff4b496c30041d520bb3067e8223c2d7e0c7f047485dcc11e609cf046c82174dfea17a70fd38219c18ce097b05bd87dec19f60e7b073385d9c172e0a070b7387f9c3f2e0d070443827b41cfa77cd05c68339419520a8904a0838c41d621f70bbe6c30041006089313ab8fcd412820a2d14108d8843eba172906ae830d419ba0dd3046e83a0c3e261f1cb2e6c3004640666cd0f5b8223c2f5e16bf063f8273c146a0ae5046c821749d9b27571b10889f4dfe966cd86008200c919a0dd90feb827dc2e9e0a3505728236410ba5ccd9af68231c158e16c704bd87dec19f60c8706838221c568148cd860083aa49c9a0e5104eb82b9411b2085d21d2833c2ee9b4d4d1ee98c52c66960b070b838221c12f60b7b067d839ec168e16c7063399134a2994d4d864383a1c5cc6097b0fbd8351c118e17a70bbd8285ca29b0e450522833b4a6820c2d0516831e29c9b0ae533265d93618020cf728065993646ee6a4d05e7828d467256a4d86009093419ee08ad042e91f92849b0a353e1c97136b4422f92b626c7ad450894c4d875482bc47cfe2d42b226c300410060a45195f83912d09b0a8b05c58212c1d16178b0625820ec2f760ddb27c6c7e4ce61a1792abc6d8c348be9678dbf80839b28f1b0a91061b5ee3611b23c80adc6c32a4dc220d5ca5c6c30041d520ca9058385c1c3e0e097b05bd87dec1cf60c8706fd85e1c1a0e5b110bb8837a419620941055c92b42831b08c70b63825ec19f60e7b06438221cea21668d86008200c1cf60817058b825041486271106d682fe41b457c8d8400839c41ae2092104585d23610020aa9344687e041a1217e9117e5a23610020a0106609dc341ce1608d841d838ec1d161f8b109b5bc361cc260f11c675dc3610021f810f9885d0419820d70ad86c302c2f256b0d8bde98c342ff9730d8ffe8b15c1b65630d8ffe836cc16b608db074587e2c15b60dbb071d87e4c58ae1792ac86c5eb41281690d86d982a2c17160e8b0bc582d6c107617bb06fe8d2f42f25760d8600928341005660daeb885e4a8c1b0c67153e97032b41b0d071e6087db2941b09c30fe0821e2a41b0ca30571588363ffa098514fd8cf72b81b25f706545b0367276261ca606c5d2490e1740db7fa89d5c2f4e08671e3f825ec3ef643e4a406c2e2c3db673f4a806c2174dfea17a7043392f9478fd6ff586008200c2dda0aed0516830b4195a0aad1c6c5afd6146a7c38a5fac234c43b173f5930e967d2a7eb0e3d17f085e8c18c60bfd0f6d8d4ec2f16172b2aba597d6147a7574a2fac38f41baa3bb6acfaceef4c1e169f586d982a2c17160e8b0bc5820ec2f7654f4af7aca21cdba16ef5849085cc29deb0b750bba8d00aadeb0d13188359bd61baa0ab2a37ac36cc1a5608ab07458312c1076087b2a7a58bd61b660b5b046d83a2c3f160dbb071d953d6a76a0972b27ac37a4150e0e8705bd87dec2e2e0a1706d18290ac1eb5b7504bd82d5c1be60cf3072b8255c16f61f7b0ffd85dec44e55b758600839ec2ff62272b9bac2ecc2f4e1fa704bd82dec14ae6d758bab837cc19e57575a2ba95992aaeb0aa906be93f528aeb3db31fa69fc02b2eb08010ffe85e0415b216d904ec85f5c3ede0d0104408240c2e064cb53fda969d415ca7c74ad3ac35542faa08350557822bc6d6609b51f595f1d61b66097306ea836cc14e20963063783044832a09910bf98282c1c260b950b9790ad4155d7fb586d99d2d412e653b523da92ed473220d2ea3dac35542faa0eb30fe982aba976b46b506ea90ed2a76b0a65070985e4a876b0db30b9783acc3fa60bd30bf982abcdfaa0993047a82be41cc21ee3399c8b98c6da617b5065c8231c1a4a097b0fe8839ece7123c2ea35ac7f1c104e097b05bd839ec102e0cc71a478dafa856b085d05d89f0247eee) (ReplayFast.packedGroup 6 0xbad04a0960641cf569e387548200c1a820a8924d1827fcd1c60bad3a718c52c66960a43058385c1c3e0e097b05bd87dec190e0a5706fd85e1c1a0e706328319518c644974e386aa830d44c6a09df3eb19858c1d3d68e384499798c1aaa1f8d0b8682a34186a09df30b183a7c17a27d630b71898d4f2c61f17044b825ec16f60a570bc39afb43e317d6384018224c1d061ec32c3682b8c1bf60b7b044b5e58e1d5208930b71898d43e2e3ffb385e5858e10023b7d3fc096eb2bcc70ea918a58cd2c160e17070f838221c12f60b7b0fbd833ec190e0a5706fd85e1c1a0e0a9728319518cb0c60de8aa31c22641b62686d20618e9eab0c7089306e885b8ce0c7614304015418e10020ea90ffe8200c189a1f0d0746833943eca0e9f06af8edf47282686d0fc0820ec11320b75049082c841d160de9047582b6c1ba21f1905529afb41426241105215268e10ba08ad05168b1ec1006089305c682a349146097b073385d9c13da327f06e885c2415e20907068382dec3ef6178704338325c3e321f6d05de87b0c1bfa0ce304be85c8c3e3948a386008381c2f4e0af10be087db2fe470c0104018c304128208c907588d2b4194632acbd91c28d480415b23860083aa4100666c33511827fc103e0a3505728cd2c62960b070b8387c1c12f60b7b0fbd839ec2dce0d0704a0823242f5a0eb1195685dc419460a4337fe85b0c3d860889058c87d72d4470ea9042e822b4eb860b69301183554171a0a35061a87f54a0e21eef04f782bbc7282686d0f5a838ec12ea3044b011c30041006334b18a58b1ec160e1f070616825ec3ef60e7b073385d9c1a0e094104f683ac44aba0cf10b9182b94123e0a42bae1d9bb49386334b0583825ecb3870e6704f68c9fa93870ea905c685c34146a1fd5351897c74123e0de907589a274b80566c385449fd0c8586085d0456828b43eda2c7b05c68f1fa85870ea9040f828d415ca334b058387c1c12f61f7b06438341c1bd2089906d89a1b42ee240c385e883a7afe870ea9040182da41ba2444305bd837ec168e16e7060b9290c13fe081f051a82b9466962099058387c1c12f61f7b04f38341c15e23a7b068e8930c163a7e4305219850e13861ec305105f90e10060ca30f9187e141bba0ab90f5c833241d3e09df38c1824fa94870803042e822b4145a2a7b05108b1ec4e2209c305c6830d4f9621fb8a221c241c2e0e334b05c6828d415e2085d040f5810efa3a0b8f073f829bc10ee09bf0be7827fc11b2631d20c18207c146a0ae519a58c52c41320b0707228291412f60e7b1b5f8d6bc41665341074f824fc1abe09df38c1ce50411aa0e7536265060e1d5208030b82983c413aa627d07418390cdbfa5f0306a082a241a5a448304bd8321c1bd208990ba49a1b42e520e9f0b838d8d4b0d9448384fd82c1cb0da334b074f830d43faa09df049f8d334b7595f03875482ecccdda6ffd04bd8301c1c0e0b0705ab8cd2c171a1f8d0b8682a343faa5f1d0bd683ac42ee20e312e01837a4150e098706c382dec19f616fb0ffd87d1c3ece0de7042b82d9c1aae0a610702827b4c406097d0bbe837f419e60bbd0b698a33ac4070e9d06ee85c4c12655c0385d987df460960a4707238251c16f61f7b067d8259c17ce0c570473827b41bba0e9d0b85824cadffb0c0107548224c1cf60c8706238399c2ece0b9704a0837a413da17ad075887df477fe304ab6fec30041d520b69044496df4e5fa09410710823242f5a0eb10b9482c1c3e0e097b0fbd8321cb6ea0d07053c96bf41d3e0ce5187156bf6100277511dbe8a6d2e5fb0e7b0bbd825ec3ef60e07058387f1c178e334b05c682a34186a1fd504ef824fcfefa1fd1074f983f6b75a177937d65fdf61006177105d88930c3e8a0e792dd683a7cf75a60d0adbec300410820d41069683744d2fa09fb06fd825ec16f60c8706e385c1c66961fd52f3e8d334127d697d8400961b414420e9f041c9dd4476fa3566af3ec2e34151a0c3504ef96eb41d3e17b92c368a84c1bf61f4505bd8241cbe49627d860083aa41006655d042082a24ef7a0bad05218205c142e314b04bd87dec3faa0b070743824fc2e52174906f48374491b977bd87548200c967a7dbd05218205c142e097b0fbd82c1c1d0e24750b945f6f618020ea905d98224c2f8670bd0ba4833241bd20c8705438261c12f60b7b067d8381c160e1fc705738265c3e8e17170be38cd2c171a0a8d061a8277cdf5a0e9f05e892ac42ee20bb10b8e828143e8a0da304128389415ba0c210ff187bcc2eb970bd87548200c2e520b0704bd8321c1cce176704f3837a413da0db10fbe83a7415460ddca59ec200c1ba24c3d0b9482c1c2e0e1f0704bd82dec3ef61747073385d9c13ce0817058b8295c3eae17870683827b414867a3d0f8c82ef487ba0dfd0719825f41bb97a3d85d983a341b1a0b0d053a8e9ec15e20cf3058e85c741466088aa61ec200c17660cc9049f9237412f6174706e38399c2ece0817058b8295c3eae09ed052190f74e7ba0d8d0586829d419e6177d05198344c111573ddb4ee87c645346334aa1eec2ecc177a0a7d06fe833cc12fa0a3306898368c1d3a0bb105025a77617660b8d0fc685c34186a6bed04ef87c642f0e1f87042382dec3ef60cfb048387b9c144e3a7b057882ec42e3a24c3050287d141cf20da32dd682b7414660e9f05ae833cc3de62deca46ec224c1c0e0b0705c387f1c132e334b05c682a34186a3a7b0f8c8277c126224c3053e839e41cea1fe32dd683a7c5bda0d2504a2820e43e4a258b06425957618020803238e9e6741112425d0464825041cf60afb04bd85bec160e0b8704cb8245c66960a4305c682a34186a17c304ef95eb4df5a0e9ea12ec20041802080305d985ca4160e170704bd82dec1cf609e7040b8295c2f0e0ba70b7385d5c12820a430596838841d6217c32dba83a8c100a0c0506ee8357c127e097d0bbe837f419e60bbd053a87d74d3ea0af30fc0823048dd9799d87548200ccdda4b1d04bd8301c1c0e0b0706a387f1c66960b8d0b8682a34186a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9306c582f4c11ca0813040d8365414f2512b042282914157216b90bc699a3412f60b870f8c993d2a25708c71309825ec162e0da2af15c399412ca0d65074982a4cdfaa0c1107258362c2e960a5b04e882872a4570e8b052583044d6417c2b8fad85e2c12960c11246a5d0ae1b9e26d32c158358c15ca17eeac15c358c2fde08d93815c2cf4a05767253ba68cd2c135a0ead05838221c4c66097b067d85d1c2d8e0b0505225af2e3f5a4738a5e5c2564594573cb861c83852a7970c011d0f83174efe57dcb8600991342d8e0cfb04439c72aab970c01040b8245c12f616fb058382bece3970ca9045482a24476541cba0dc836cafd970ea90fd699b2cd9960ce92ba5820bacd970ea9047495d2c139d5acb860083aa416d20db10fbe8e8bc527e1f70be65dbbd410015ccb867293132d9970a5d06f698c348a666042b265cb4f414ba68cabc65c20c45d4558cba4d19584ad1970ded2465d22ccc08570cbaba587f5c2f5e0b6f0537837b4c61a0a5d229994ccaae970c0107549852c18820a510728835443eee0877046c821743ee20e070683825ec3ef61767040b8219c4c3e0803045687db4193a1ec313385852e18020ea928258290417e217f1040482ba42dd20d4f05c7823642e520b070b838221c12f60b7b067d8205c2dce0c67054b9e12cc61a6d932e965e12e18ba082d1d0f85d744e223d06a825c3aa417664bf30b5e87af4137a0dbd0bbf87ffc3ee616ff046c94e2ab7170c01073d8279c497a0940a9c5c30041bda085d3d4583554171a0a35061a87f54143e0bdf059f983c4c1fa0d9f04569c6ccad16588b04a083ac4113a0cf11adc85d9aad170c0113ab889f415d97a8b860099fcc115a790b059f82354ae160d9f06729c6cc9fe6588b04a08b3041d62097b0bb382272b11708030449839ec1af6097b05bd8381c3ece17971f9a87c742e461f12ab85c2aa4118a3b7d1ca082f8cd0da083b061d838ec13520e8b06c587e2c11d6179b056d8296c2e361eed38855e42e596a0cc905838ad8c3db9710baa0593fcc8c160a1f18c889c4415e2081704bd8301c91460e30a305c7ff410061705307890694c2c67d3305ef838e41d120a832dc685f0c3d862634aa05c200415ca1f65050f91dc42ebe41a505ba87e04fa660d0d049082c84198a1f24a7f9d3b34180177f39b1088f0444f967f3b99988dda8fe70e8b06b55efce18020e7b0bb38b57297e70ea905d996acc3e6a08b5065a82ad42d7e0c7f0bb9823cc137e08d923398217410020c0127b9822a4160e17070443825ec16f60cfb073d8205c194e0c673479821041a82597305728339417de089f30789dd449e660b2104ea96eb4190a0a89056f820e43e2968f386008200c128209ad0fb682bb43d860a4306519d7429ee708c90664830fcb2e60ae5067287d9417de089f052f85d54eea20e79073a8a27478ba0c850686820ec1c720cc5074598fc2b2e708ad06009b9cc12f60e7b04a082a24145a347b06545b9ce11260cfd04d38235c19160e4ca339c30041006089306aa82e34146a0c350fea82fbc15be0c3f3078837b4c61a60fd380e8227c10ba08ad38d99584cf76608c904a0839ec12f60d470fe385e9c132e1f6d0f6187f8c4df97bb384018224c2e5255b304bd8351c3f8e17a704cb9d8343eda0c250f6187f8aab670c01073d85fec1cce176704a0827b4c36571b385e8828b4d16561b38400838841d62255d27998298410261f41053c85e4c453a0c84ad59c236495656ab38ba487b72956748b32d995cace1d520e070683825ec3ef60c870f838f3f2996717a70433825ec3ef60e7b06438341c989968b3ad0682bc291670ded318682974d06560b3869585e6c15b60dbb063d8f8da9e6708010fc08a664102167338554821aca52224b6ad99c37b4c61a0a5d30215ccce3fba6b0ca999c37b4c61a7d1ca199d8c74de197d338400820ec14760e8b0bc582a2c14d63566a299c30041d52080334198213411b21f5905ac85f3c179e0cf70ba7828bc1bd2085d045682a1c1d0e09871e3f82dec3ef60cfb0fb687d9c2ef60a1705b387b0c145a271104f6898d4128217232db85a0ce1802080339a985f3c179e0cf70ba7828bc10ba08ad21e99cb4c3d861f6d0bd38219c78fe097b0fbd839ec1a0e72d0a1e9c200415ca0ce50fb287d3c119e0ccf30788e50417c6686d041d830ec14760b7507458362c2f160eab0bcd8296c12961eed20d2820441a42092105cc835f45e4572d3a669828b43eda08671e3f87dec1ba23b98a669c300410066a312069825ec1cf60e670bb38205c128209ed3d888290a81a70ea9070385e9c19e20af10fb6836c416a216cd06f49e3b43fa20be304675cd4e1802080304499914cdb260dd905ec85f643fb209f706778360c3f060a6f042e822b4d4a659c304bd82c1c118e1f173b29828d419c57653865483a24195e6c53049782b943f096a5384449314c195e6c530497828d415ca304106545b14e8c3a60f0a629c30d43f6a2f5706545914e180208030fa682334199a0acd04c7833fc13060e7f042e87db42f4e1fa70633825ec16f60cfb193f85b9c3f2e08870444835741952175d053e830d41ba56d93860083aa410060893394982fc42fe2080906a782e3c2e52085d045682c1c110e097b067d8279c102e0c67054b827744e221f6d0f9187b0c19c57293860083aa410065b230b82983c4d3c67013042e822b4ac26334b06aa82e343f1a170d054687f54f35a6a310fb685b343d86711305c185f0c9226097b070382e1c16ae0cf1057883ac41b620b5104a0837a4a0e278ed0bbd8222416320be30fbd85c7c12ae46eca489c39ecbbd97113840182ecc11260ce3131a87c5c1aa60b5304bd9a742ac270c0104018224c160e1f0704bd87dec1cf617fb073385d9c172e0d0704a0827b411920eb1053089574113a0cf1065185df47dbd701386008200c112609ff3af198f8c66960b070443825ec19f60e7b0bfd82a5c128208c907589483414c163e3840183554caba0e8307219b7f4be0575e386008224c2f5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d5065982154197616bb053c82be41d16178b04af828ec9dea3c5d13c15261e17660cfd0f6e85b7419920e290499835741ae60e7cbb43c3aa4190e09e73559837a2f50f1fef14de983c2d50f1ffd06d9825cc44560dbb05dd83a2c1b16083b040d8256c3f26179304f182a0c1c460c230fca8a3ec12ea340306fe5021e1ae228b7199b57c1e7ac20ea8b783c3004100609410bd683ac411925b7518718328cdff94b07861e9116ae60f1f933c76830ec13a20d8b0ba55741e2fba6b0cb683d9fec13924efb22838bf6c8665450787549841ce19608e9067485d6414ba48cab083c20042de216f70b8782a3c3f1e0e4f048087c041b1e08d93a0385fdc19ca085d255891fec1aaa09d51860837dc63225ccaba03ce5041476178b04a582174102208ad3003837dc13aa7ffab003c2b94f6466bf4bffdc5c14e9a20a0f061a8b83cb196765ab3fdd5e34d6f547fb87549cccccdb60bdd071e830f4d6f64efb377d8903ccbf670cb0474833a42eb248cab2fdc5bc42dee170f054787e3c1c9e0df706c7987ee146a41fb857282364f646502ab77dc5c148df54efb875485b5c3ed24333386551beec1f616f10b7b85c3c151e1f8f07278363c2fee0e912e7dc2364d9f70ce5267dc3aa4115a085d21969f2c4e3660b690ba4836c4fe46170d30cd583ee1d524333386585da411d20ce90bac9914c86f67ecb04ff922cc83056b7b8be78275c11ee174f21999fb2a86f70cef2e685f5ee10020aa905c885e443f220851062882b5c17ae0ab706db829dc1c021701041b87b5c3f6e0e91046c9eeec146e0ce506d99a1ec1d160a4b06d5821ac1236083b065d820443f26179304c288abc13c60a0b0bf9822e41a1a0c1506595a1ee1d520db30475836ec12e621a30456821749662093705b485d2415ea0c7130cd5eeee17c6465b181387ad42d9a0b37045682174186a2c7aaeddc5d64c9956dbb9b3782b2a9b770bb905105d6ee10020aa90ffe836cc10760c3b051d838ec12760e8b06c585e2c3f160c4b0fa585f2c2f560d6b047585bac3fd60dbb059d85aec2e3608db04e5825cc1bfa0e0b06be8302c3fe62dbd0686832cc1b6a09b5060c8351415a616e506b8839c4f91a0c0304908f1cca1b5773b86d982e8c1ac62fe1063185e8c3e660a1f05fb82fbc3fde092f061b820dc183e0df70fa78207c15b61edb074585e2c1236089b062d82d6c2e561f9b0bdd825cc90760afd0554821f41ad241cb06868a00c48ba16ef361d87ad43dde0c35126787d94f8716c3b857782d948875743ba0d28b74aa8770c49069882e62887724cf046c8217499666b54a41dc2aa41b660dfd0705835f41a1a0d69045682fa4136a0c190f778f73c1bda0c35074487f341a8266ed35888933c7ba6085d3ae15b76e14ba5edb06b18bf8418c617a3041b8307c1bee49db856d87b6c1d16178b05ad85cac82b55edbad6d99b6c13aa083706fb9116acdb71ffd15db8ecfc1b655adb8ffe8ed84183e0b5b0bad87d6c11b609d507458362c2f161f8b056d82cec2d760e3b04d99a36e3f261793386dc250c422150db840082294194a08a1067c57d6e3f264cf10bc953d6e15520db3059a85cd4161e595abdadc246c3e360e8b06258336c72f5535b8ffe833943eca1f1f062f8e0b415060de3071c882a2cab7214906955156e5d6a17c32e8c5656e3f5208732094837bae2b709d512ef5456e3fba17bd0bfe5056e2ffa6c3905fe5796e94b6279cb72dc399412ca0aeebb2dc5cf4f259565b86ce8b1f4a8b5465b840082aa42f220851109a5296e1a56172b045583a2c2f160c4b041d87b6c10f64f9aba2dc2cf44c3d545ba22d82f749839445b86ce99fcaf0b7173d2306832a4dfea3f1105835416e15520d0d04da9e5b41ad15f9b8fc08242414514f9b86ce9166c5185579b9adc8fcd2cf370e853e6587c92f7370ea906438fe12d7370801061c8321458e609850fc085d04168273cb04e287b941cf20b44b2cdc2b94b999459bb98687e4af337261d0f6a904541bb62f4d1dde5466eb596769ab0cdc3aa419e20e0704bd8321c460e3a2ebb4dc37a410620c7d0fb887c641d62098904a052a6ee8560e59049e965ac8936096506b282a4cbc566fd506088b87c1295449b852e837541ac617ef2d8d97c6c1d163401043e9f0ac2ff95f1b86d98292c16b60c110bfe82ff4dfaa0c0b1a0156c6e15525ceb1a00835a41d160b2b045582b2c10560a1b048d8316c16b6083b065d8362c189617fd05fe8232c3f96081b04ad821ec177a5deb350d9686c1a1a0bb505f182b4414395a1ba93c836cad4370db31b03836cc1a1a1eb53f5c825cc193e1ff3060582394cdea0b93045687d4c142a1fe50f7187fb410520b9507389f2342f120a79049882c94148a08c70663825ec16f60dc72dba8209c2dce1f4505168d9743eb95deb8fc682a34106a17d50b6f828fc18020db305d988b3c1a1a097305f987fcc181666f505c9822b43ea60a150ff287b8c3fda082905ca9cdd41ce21789053c833b412620a2d307a573ae155270eb0bfe82ff41c320db31b6183a2c12360d0d07058c0bae1d70aa905ad85d6c3eb60cdb07458362c2f160c4b0be5836ec14b60b3b051585aec3e367d6b0414820642fd20c1cbeb5c36cc1292656b04b982b4caad71fd30559595ae136a0d0d06ba94e42b2d70aa9044c826a4bc560a5d06d997aac16b6175b0fad8236c19b60e8b06c585e2c3f160c4b075585eac3fd60dbb05e58386c16760a2b0b5d87b2c1c761f1b06ea906acc5020be10bf7825cc5b7a1f75068699eac106a17d50b6f828fc3f121fd33b5c59eae155275ab064c87e241ce20a3f31d582f94c4f163ab86d982ed415a61ec5337a85fcc172575ab841482e6416120b3105f287ad42fca3a03047c83654aa4a0a3ea0d5c358cf85617eeaf55c2aa42ffa0bfd05de836641afa0999054c822b41ac60ea90401836cc2fde36c307458292c15960dcb04158246c10760cbb06ea83434d64208290b5a8304418120b0904b9839c4142a1eb50bf287fb417760b51337a8327cad72) (ReplayFast.packedGroup 6 0x60d0ad7bc7ff4106a17d5065792fd41d5d62f7860083aa43ffa7e77052082fc42fe21ff1040487c3c1a9e0bf70ffb8303c6c066f77041a85f541c1e4bf506875bdde3ffa0db322bb8383c11a60a830be9820cc12e60d0f06dd823d4127a0e8b052a82d6c154e17fd04bd82ef415ce0b5ca2bbc923c197208a70653825ec16f60817066389c446bd97e778554836cca26e0def041b837dc3fde091f061b8287c15de16ef2c3b83984499e6fd50bf9825cc1b76087b07458312c10560b5b35908b4dab0ef1ffd040196cdc13de08f5239b90cdc3dde721705418390c836e085d05d8976dc72ba3f350703825ec1c4e0817052187fe416260864aedbc200c150e0e8704c382dec3ef60cfb0fb38285c16ce0a4304f6832b416260c9ca0dbc3004105a0c5d061898adc72ba0c870743825ec3ef609fb070385dec11e20ab1205b58ade180208031c5a932cc1c0e090704bd82dec1cf60e2705538205c1bf60a430ffc82554be6e40b784a082e249b755f3786008200c15620861043285c8c11d94737a19b82f543ddd5b378ffe836cc3fa6083305418250cb22d43378ffe836cc11a60a830be9825cc1b76093d074582d6c2ffa0ded1a0182264de495137875487ff4176671d70b5e826f412ee1f8f06df85dfc3ffe0d9f0baf82644f86e08350bea82f7c97ea0b3ebe1bc7ff41b664bd705ef8234c150617d30419825cc167e0dbb0bdd823d415f2093d074585e2c526609eb04bd87b94118e0ae70fc282d7410720c091f6c52f5e18020cb90bda9da5c11ea0af90fc28231c198e097b05bd839ec154e0ca704aa82a5417127b70b8ebc200c176640d70ba987ddc2f3e08df04c89f35c3fbe0835065c85ed4112a08a70653825ec16f60c87048390c52f9af1ffd046982a0c10661f3f0bea823d415f20c55055383a9c12f60b7b070382a1c862940d7860087ff410060db33c2b87d34159a17b7065f82a7c12be230320ab87b7c11a60a830be9820cc12e60e3f06dd85f5411ea0af9049e83a2c52660b5b04bd85ff415ce0bbd04ae5055e106a0cb90bda9c95c7e6a395d064383a1c12f61f7b04638229c2e4e5456b92bc381c120e0d0704bd82dec3ef60b27065382b1ca8af08950fc282be41bc97857a2f397f9c982e09913ab39e65cd72e0d1f049e82174865a2711040b8245c12f616fb070382becb9956b978ffe9765c163e08d30541820cccf4e171eaecbcfcd47eee29810fb185d8c170a23b8a2cbd90e4882d799785f29b25c196e1f1f062f832e42f6a71a714c09da5ce22e1f6327ad5da5e18020803101787e146da60ca30b7c89c445202081704a0825ec171208a715805b25e3ffa721705418390c12864717378b823d4c12e65170f5c95e6c5f016097865c85ed4e34e2981388b5bc5e1d520d1f065c8a60410ba5ef4a38bc200c9a2e0d1f065c85ed4405e29810fc28d7b419462901042e931329a2f45170b8f832e4ca2f29811f9a5145e1b661fd32c8bc25cc1b760e8b2eb35c45e11ea0af90fc28231c198e0ac704bd82dec3ef60e7b07138205c104e0d9706d39c9241c9972178ffe8300c2fa60db30569825cc65560d3aa60bc20d42faa681704c89405a882f1ffd066f92fd4107d68178ffe87e7c97ea085ea80bc24f47e6a432d1f888381abfcf0c010754829441ca20951071b834dc1322177107038241c12f60b7b07138205c104e27111a7185c34151a0da506c2820928bcf0c01075487ff41b66088d04c685e34d6ce0a510728825442d6e0e37069b82644a1ce44e705f28234c150617d30419825cc116e0dbb057c83a2c5266083b04bd8264c3f8e7d70a273c8c3c2e6e2711065c8205c6f760824a873c7ff410260c230fd282a0c124e08d305bd88c3c182e2710a3b3c7c7c13225b67b7528e572d6cf09913ab38e572e6cf09730bf987fcc132627ed05fe5759e16b6083b26b3c8c8c13257567864383a1cdd4a097b0fbd9ca941a3d69678554836cc3e7a08bd055e839dc109e0d6f05df82dfc17fe0b5f04cf8307c76c209910bad87d6c1b16178b052d82cec2d760eb304d982f4c88ce6ea51cae9c19a88cf1ffd041a85f541bbe4bf5069f5c19e3ffa7fa704a185d0c10397fa78ffe82a0c15a6083305f2834fccf4f08f5057c95e6c52655ba78f66821b2d74f0adb06ed83a2c1896084b356c50e9e3ffa16bb0f5d85e2c3f160a3b073587e4c2f260e8504f18a81ad34f0b3d3d918bb4ae34f27ff107b5469e19721f84b0d3c2ecc1cae6d74bf53dec8c4e2229f91ee953a9e3e5a086cbb53c9c4458a556a786758256c3fb630770f928244ad54f0c010401825343e9a08cd05668310c1b6e0a8f0fd7833fc1306178306ce9c09c18ca0a65073282594121a080d05068257c153e1fef051a823641a7a532705d18318c2f462fe104b18ce4c93b55327844982ec4e84e72b30bb88fcd416a20e7f061e9309c12f60b07046382b9c3e2e08a906548238c19920c090744839141c7e1edf041c9b09c3ea6095d05de85ff43eb654150bc58bfdc6b0616bb041993792d84f2b0704d95309e190e7f46ba13c7f442ee20e070683825ec3ef60c870f8397c1ae04f0d3d2fe382164c8a609632f2d57f1efb8e0ba306b18258c3fde0e7f051a833b42f4e0c6704bd833ec190e08871ee997c1afb8f0ded075482eccd09a630d25839b41cf50e0e7f0b82828d4f88e6f4704bd8321c164e09e7052b97c1c2e0e1f07044382dec3ef60cfb0b7387e5c1b4e0c6706769fd1c11120d5d0bae82ef414fa171906fe833cc1ba6097d0b6e9e42c1a161f0b06f2839342f0a4c52bfa3c3aa4460e7686b7a3c2aa4160e0ae72f83822a419522cb5054385e241d120e3f05bd87b7c11aa0de7042b9aa1c17e60d750fe9824cc2dba097d06fe82ef410fa095d0fa9832cc197616bb074585e2c1a560eab0bd587fac18f60b1b051d835a43f2a5271282d94ed41a6208f8be23c22347ba61759064382a1c1d0e097b05bd87dec15ce17e707538379c10ae172724c3825f42efa0dfd05de8357412ba0e29074487d4c13ba1edf04f282f4c1266))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97305f98302c19e609931f6187b8c15060df30be185b0cf9bd713f8bc487e543e6e0af90f648e20c3f096e3fa21f85be4947e097b1e8182f443fa25f1d057a921c2947f0c01073d8311c1cce176704a0827b417a20e9d0bb89fb44134a1f98a21fc7e14118e324304bd8bd8a907f1ffd06d985e343f1a170d0546820d42faa2ad3059b87cdc83be1f530469825cc15060bf306058264c17621ee30bf69869c10da0b7b0b9682c8c3ff609070fca85dc42f120bd10fe897c742df20a60a0efc7ff41b66097306058264c7d8617ed054193c9410da096d059185c541b921f94a96fd5d7cc5bf54df328f826caf9bf080304498cd8c1486223504715537eabde0b5b0bad8236c1d160d8b0fc582b6c16760e3b2f7787ff41b660973056985fcc6121575f8ffe836cc1b760bbb0bdd83a2c1b16178b05ad820ec1a760cbb0fed87b6c17fa1ff33caf8300c12263ec2bcafd007c3ff9595f840082aa43ffa699f0f78827c41be20c690fc7824043e020d8f040798c3c10520a35046c9ce7c8f3e09b3342f836ec2f760e8b0bc58292c13361edb0ff0839b412da09230ba182a0ad0bf0db3202f83a2c16b6605faa4782ff280bf1feb056d97bbc141e0cb91fac829e415f229d2a3cfc32ec2d760e8b0bc5836ecebdd739f8759832ec15760e8b06c587fac2fd61795048782be47eb20839065c83854141d699fa8cf82ffcc23e09fea8cfc7ff41b66711f057f85bfc1abe791f05e99527c853e0e8b056d836ecca3e09b3390b82a0c12867366a14fc7ff416b6083b069d832ecefde09b2aa4fc3aa41b660be52e8f836ec1d160b5b065d85ff417fa09b30ff98234c6a760833049f85f5411ea0af9399c8d00c4986732914998226412f60de907038c38aba3f0db3328f826ccbdde548f17fb5947e2d76178b3af75e47e1d66591f865d85aec923f0e8b3f375c47eb6de76ef308fd087c1d160a8b0b7582a6c15b60dbb230f9987e82de0eb2a30fdd7bc2f160d9b0b5d826cc8ede5eef0b7291fba843f1ffd06d982d6c10760d3b065d82ff41d6609b30ff9825cc2f76178b0f6d93fbc11a6401f85418844412463e7304c953fbe3ffa77efb90b82b4c12864d66a3f7c20043ffa65ef3af785e2c1b3616bb04d99c85c1506174304369560412d975ef8fad957bee91e0bfcb2f7c2aa4bdde09b3055d85aec1b16178b0bf58dd2c3eb644b9068a57bbe3ffa0db3046994452eddf1f3d05af8ed8416b61f5b074585e2c15160d9b0b5d83acc13661f5323b787f3c11b260ef069f82be47eb20cb90b5c88ee41bbe17c3046997492c1df0e9504199749411a60d3d06ef8cd2c2f6a0e8935b851dbefe027b6fb50099e32b6df0801051a820d42faa466f074582a2c1a560dbb38b79fc0414520c2934b7834fc1bbe084937575a5bee0ca766537ea5c5be3f9e3c033b37905be2d767e6f8bc587d6c2ffa36c305fe5d9be1b660eb30fe9825ca8cdf0db305ad832ec76c20bfd0759826cc3fe609730bdd821ec2f160c4b05c5822ace14a3c030567820cc11a6353aa437c2aa41b660969059a85cd4196e0b0f06df87efc3f5208730f5f8317c955e0a35041a85f543d9e0cdf041f93abca35e0e8b06d5832ec1d6609b3220b85b6c1bb60d8b06258206c10966ccea8d7c200415161feb3f809833cbf356eaf848487e029d5f082b049583a2c18960adb04dd83acc882e09b2a557c7ff4604a098d046c8e5743d9e0c870743825ec3ef608c7045385c9ca45e0e9506f292cbc10560e2b049583a2c3f160c4b054582b6c173609bb3e7899e341d66096d04918aeca965f0801271783a2c1b560beb04cd832ec1d6609b30fa98923c19be4597046985b6c1bb64f2506c58312c1c2a081b042582424c19e1f80a717c200415161feb3e789833c14521f81060482424696e0cdea917c20fc15f251a7321c5f0be15520db30fd693d3c15b616db0f6d8376c1d160d8b0bc58312c10560dab05ad832ec3f56081b0bdd8212c76c20bfd0759826cc12fa0bd30ff9825cc1c6a0b350b9a832dc2d6e0b0f0f8782ebc197e0dbf0fdf87ea41bde1f1f062f82644d99e75672db39563cce5236d327ad8e58c118e083f04bd820cc1cf609e72e65824f445a6658f06ee87b3c2f1260cf12295b33e10020a35041a85f543d9e0cdf041f8234cc19e1f8104849583c7db160cf84008212418520b2106ca5bd3e99661f6ca7a7da59cc41e0cbb055d85aec13760e8b06c585e2c18960a8b0bd587fac1cb60dbb05d585fac3eb6092b0bfe82ff4a29e764f34a7c2f5c2dee0baf1b615453e1cc224cf0748888ec13220def041b93052ec9f7a4f06f79993e106e0df71b615e93e18020aa906d99923c941e518f059a85cd4196e16b70f87832fc1b7e1fbf0fd487c7c18be47673ab39563cce524f5b1b698e58c107e08c70f63825ec2df60e7b0bfd8299c989a658f049e833b44c260a2d0be1825041c420ab10530823e42f120d94aac7c29e45869658f84d683ab41ada3cd91b698e20c13622012a8c7dfa3c1b6e0a8f1b615fa3e9d1e0a370bfb8db0a9d1f668f05bb8393c6d85668fb54785b5cc61e173d32fd5aa3ef91e5fe71b6182b5c14ee5d97049b5f23e6d860b91056b829dcb6cd748f86d99523e3fe60972b247c5e34146a08350bea98c3c941e660f26879fc3c1b6e36c2bf87d5c3cbfce36c3049b99c3c146d570f85bb8db0ace1f0ad7053b8fcd41c0e093d04bd8205c4e227ba4b187c200415521ef104f8820a411ed4d0f840082aa43ffa0db3059a832dc161e0cdf041f87b3c172a1795042487e0411f20909060183854ac1f2df305145983e15520db30ff994e443f520b7ca507c38d4156e170f1b615883e1d521ffd05d983acc13660bd30fa9937dc116a0cb50bd785afc18fe0bef052f8227c132277f7041a85f5415be4bf5061f5dfde3ffa4577056f8234c15060833061f82be418aa0aa70753825ec16f608c7060b9da9a9bef0c01040198bdc1bb20bd90bec87f5c13ee0b6f0597824bc3e5e09912d7b97bde3f0a6ef784638331c12f60b7b3dcd8209c10ea) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf21971ba3c861002394105f182b44f1da083b0460a8c838e43bb210472b2c84119dbb21c190b2c84119e0d4523f9bc48396432e3704008e50415a2281d041d87d0546430e8b056d8c5f30643ce216e90a9084119ddd218449bc4841d160adb06dd93e341c761f8b0b8d834342daa08d5056785b3c197217b50fc282be4425e1f450f6987f8c1849f121848d820ec1a1a1f930b6a823543dc60acf0b67832e42f6a1f85061282be43e89ce218fce8c5fb1c4309c938789fa9b6c43655b13ce7588611126580cb10c2aa41b660e35049a834d42d6e09af05d7822fc2f7e1fbf06cea5085844282212fd49c2643d9e0b3d3f5370887784282218f5fbf086187ad420de10c2b94e1321ecf06c882cf5984308ad3ba6630863ffa0a5d386d826cba8430963421065086146ae421b84c87b3b48430ad1109a71086131ec6c0c210c20041552b78106aa828341c1a0df50ffabdf042f220c510534839a414ba16d568208f75c18760a3b4c208362c2f160b3b0b5d82b4c1165f7c1840082aa5fb820869063487c043ffa3dd72e83820ec18760a3b07458362c2f160a9b059d8366c2d7698410b6a822cc15a60c0347c07f7063ffa98c154e08ed84ba4a0b5b0bad87d6c11b60e8b06c585e2c3f160adb059d8366c2d760e3b0bc98288cb74e2110d4e0c2aa41b66eac14360838d4166a17350b5b87c3c175e0cbf06df87efc3f5208736760a5b04cd49cec186f79d2243d9ea6c12d40a5b061516688104c569b0611b28080e360f9104179d86c19eeb98c3410762e237da082ff3d583cac13186ae30395830aa90ffe836cc3f5208734e6087e4c2f26b4c1133783a2c13360b5b1df96730610760e3b074587e2c1cb608db1b626d30617fa0b5b0fad83a2c2f160adb06cd886dc1505b8c18bfeabd0417f998c18ffe8300d1e8272111db085ff417fa0aa90ffe836cd5e821fa904398a0bc3f260d4304b68afcc1335af419b6183a2cba218f4186d98398576820e3505df8f75cc61a3c2315918bc8bf6830e8b1b616ed0615520db354a08378c3f26083b071d83a2c3f160a8b046d99a94fe023b610bfe82ff58a8236c3059a85cd42d6e1f0f05d7836fc3f7e1fa90439837bc15ca7cf0e2a0c300410061f4d06218263c197e178360206a5061802080340a087d341886098f065f82dfc2f06578d6020605066646083b071d83a2c3f160a8b046d99a9476c217fd05fe8db0c2d6e1f0f05d7836fc15520db3059a85cd43f7e1fa9043987c7c1bde08e53e786c9061802080306ec82f642fb21fd704fb82dbc165e1f2f054897bdbd88308c70b63825ec19f60c87044397c1ba8837dcb14548db4bc88317b70bbf9edfc3fdd84419ff09f72bf083247b37836e10612e66b650bfe661061b66083b071d83a2c3f160dbb046d9817ba08309e304e68c09bc0831ffd6340836cb80830c01040182334159a17b70bbf833fc1306702705e763e063e5a09cd04366de0610020aa9052eab805b3020a69073485c05a7020eb3065d85aec1d16178b056d836ec14764f8ce9c0c7ff41b66e581041d830ec14760e8b06c585e2c15360adb06dd82cec1b3616bb04d997bbd85020972f2c0c7ff41b6617930bf98308c6646353aecc0c7ff50e020eb304d9bfc05430266db13298246c1a36b7010b8d6860610020aa90ffe836cc10b20c59072c825642fea0c0d5e40821a43e02fa810fc985e4c1286c6818bf98308c6a75fa818ffe820ec18760a3b07458362c2f160a9b056d836ec16760d9b2f7794e45850317d3056985d0c9d4dbc818554836ccbcb60e35059a85cd42d6e1f0f05d7832fc1b7e1fbf043987b3d01020def4440820ec14760e8b0bc582a2ca14988818ffe87e4c2f260943061182a0ce5b2377b35d36020615cafe00ff80c2aa43ffa0db3045e832f413fa0b5b0bad8236d6e030e8b06c587e2c15b60b3b071d9a36b0e030aa906d9832ec2d761ebb074585e2c3f160a8b056d836ec16361f5b051d839ac17361f930bc9a780410b20c59072c825642fea0c0d4a80822f4197a09fcca80c2aa41b66730d071a82cd42e6a16b7058787c3c175e0cbf06df87efc10e61ecf4080837bc631e0a352fad8c0930203377b2e507f8062e0a318f051a8c0933c0326531db099b6b5c030c6505328399412ca0d65048682fd4101a0a0d3e17921fd1402e2010b7882b5c3e1e084f3fdf82e3b14030b910b6b85adc1cee7fbf043b78806ddfee401063b85e3c1ade0b7f04cf8307c76c20aff3bdf82d6c15220e8b0fe782a2cfffde4018554836ccc7fe0cb7058782ebc197e1fa9043987afc1bde1f1f24378c63c1cc277ff074582a2c1cb636c53fffc7d6c2f160a2b06cd91dbaefff1ffd04158266c19760e6d04b6826cc12461743124e91dbac7ff7eff040f87edc14de0e7f06c783a7cc5be77bf06dd821ec1cc2320324ffc3a2c1896082b05ad822ac91497effb16f8caac843d6eff8759832ec157616bb0f5d826ec1d160d8b0bc587e2c18960a8b0be5834ac3fd60adb06dd82f2c175617eb0fad828ec1a960b9b04958ed842ffa0bfd3fbf9a53cb6fd7f7f86db82a3c197e177f073f87fbce14a0bcf3dbfc2a44d54d5b7fb6bf832dc161e1ebf06f787c7c90de318f07309edbadaff664f32bf87edc1b1e791eb2bfc200415521ffd293f82a041c02170106d485ea4146e4dbf11478398418520a29073682c24129241df04698205415060b2312ec549fe10020aa906d9825cc181609931b6185fb43de209f1048087c0412da08290ff0521fe1c6a0ab70b8782efc137e7fbfa10f83a2c1b7662df330f5defe90de4dbf2caf820ac1456092b074585e2c18960dbb0fad826ec76c20eb32a6f826ca9b7f0aa90ffe836cc1cd20a7705bb87edc126e52df0759832ec157616bb0f5d83a2c1b16178b0fc587fac15b60dbb05d585fac3eb60a3b05cd85ff417fa0bbd04be920fc9e7e09730605837b413263ec305d887b8c2fda0a83043685f0c2e5a0b233e6f85ae4e27e6e3ea79fc2934131a395d06438361c50c6097b0b7d82d5c1aae1ffd0401836cc1766) (ReplayFast.packedGroup 6 0x75bb074582fb42fda1fed056d836ec18f63926f168c28d580220c01040182ecc1aa60b537cb0822b51c221f6d05169a7441282097b046482c1c13ba334b06f38e74c7ba5b8d1b55382f3bb1a3a0d133f966346129a1f7f06e7828d42e7af96137fa99605ac4217593c2d683462f460c637ba8a6b83fea30e3d06eabed44174617a30631bdd4562a253f4fba8c20043ffa094d06a685d343efe0b010640a5543f6a30aa90ffe9116cf6b60e030581b35442ffa0bfd1cbd885ec1d1634030415834ec19760d99054c826cc1a1a0829050a82b4b9aa308db317a87e2d11220e3b0bc96554617464a9af2a8c34ac2e5608ab074585e2c1896083b065d87b6c10f68210e4a8c246c1636e1510b8d6c54616b61f5b046db85461d16178b0fc582b6c1b7616bb071da08433ca3e2517d287b9461c1a279d069585cac11560e8b0bc58312c10760cbb0f6d821ed6f21fa51852eae14374a308010ffea18441a9a0b4d058083204c06a4bcb04cd9247c1b35e2518ffe836cc3e06088304298314c14a60e530639829cc1aee0a4f047f8340c2f661eff05ce8258c187a62215b10822cb70a3f8916948aea4555228d9171c8836cd2f220e0d13ce834ac2e5608ab074585e2c1896083b065d87b6c10f60eb35bc882e74417a1792dbc8c31bc14fe8210cbc8f1e4418de0a7f222d71e46173abd11040087ff415b216d90f6c87ebc2e068b91d9c883555d121b391f448837555e220b4ef1c8d1ce4431e2fe1056d87b6c1d16178b05ad85cac4f3a0d9d75706364617ba0d9d754882e8c8e721ffd061e838f4166617a3063187ccc18de09ff073f85f3c15060a35470882b6c2db61edb4648a12441d160d8b0bc58357c1d3e091b053d85cac2f76279d06d9825cc48ba17750485834341afa0db519906ea461cde097f430882bfbd523ca915548c32fd2c41ca91f148830f418de0a7f2f2d74a4610020d81518878a46187a0e3d0637827fc1cfe0a7f0be7828d5b12284916f0883a7b1923d96119a58f74c190e0e8704bd87dec118ef010c248c2395f421f891840083a052621d891861e831bdfa21e891f848a22447aee1792c448f14441b65f0918554836cc8dea62f50bfe82ff410fa217b3046835a412e6179305bab2c435e230db306fa87fd411aa16d51a5482abc115e0d2f0472832e5162262f519e882ff41c2609736588c848cad4d8b118b9782be43f0a0d3d20c664c46130286110fdb68c4610020b814188e18441b1dfd11853fa24437a230db311bb829fdda23603504cd8366c1d16178b06dd87d6c147609732d8682ff38a23d911060585fcc583a0bfcec88ce48c1b65991186ba87f4c4369a91186d98d00d70818911b878a7843e2230a4b04a58352c1d16178b0fc582b6c1b760a3b5f08c7aed0421de11e790b15833c230d9d1901829c411b248b2c708c39ec2ef6097b0fbd82c1c1d0e3dd319a57184679aeafe0c308c2e75f841fa1197318f74cbe0e314b422082c1b54230c01075496c441862386325c6837a415122a7ed108c7eb41b3ac010c108c7ff41b664de517f0826cc12e617d30bf982a0c12860d92da08c20ac12560e8b062582b6c1b7609bb17f0923c4bdde0eb2cc08c351c118e0a4506228239418f1f011850b882cb602308671e3f87dec3eb20d073c65700472cc2b16106f6aeb8417ba89e104c8aa7835fc308010554836cd47c20b930fc98bf8418c60adb0f6d8376d4bc20e8b0bc58312c18160acb05ad85cac10960dfd18678b74c10fa321cd1f0c278d7bc2a5e117f0ad7837bc30adb0f6d83a2c2f160acb0b95835c43fda3336daf0c36ccc61a28b71bab85e4b4bc30db304b98d4ec1b7617a30745b0e8415964086d4f0c38f415ca764cc4f0c364415cab360d8f0c7e4c10760c3b049d83a2c1b160c4b075585e6c1b760a5b04e587bb4e876080105548f35c3f020d210490839c419a20d6920e59e5b375c3dce16970a6b8765c2eae197f08318c2f461edb1d809056b65c33d2505ad74b8610020aa90f78b6d850ec208f70b9e82b959841dce1b186b0e84d61a17fd05fe821f4af1ae4e1222d85cf411ede4e1840082aa4da0e8f610f78824043e02db61047bb4d84cdb63177046a85b541476093b04878283c2f160c4b23528252c139608e5050885fdc15a20d70c7b0c2aa41ad2608d16de826643f260e8b0ff68a7f30ec30dd5063185e8c53eddb6187308f94dd6c30dd5071e828a4cdb63d2504156cd86a056d36186008200c109a3dd3064382a1c1d0e7c0926a6825ec16f61f7b046387d1c2ef60a1710598291418c209a3058271586d6f65dbb28257e5862f4e2e07230676586160e088704bd833ec1cf608170b63882cb62c30aa9042c8316414b20e5904c8bd9855cc20d690b9585e2c3db62fe0d730c23dc15ca0b3d35fa7d986bcb608f705729c0ab2cc30ba30fb185d8c4e225fa9040b8305c142e091704bd82dec3ef616fb04fd8231c3f8e08a70bd38265c16ae09270fb383a1c178e0d6704ab82bed1c42d461072c823dcbcb5d461f23095e3411ede461abc6824f4d6f667f30feeae68413ea0df50554837b4d09a630d04f6822b51b428f2161d0abe841d160adb06dd93e3483960d69043e9d6eb5f430db305658372c1b560beb041d834ec19761f930bc98278c1416245d70208b7cc12e60cb305dd82b4c1b1608cb3a46838545d5e0995354370e861a56172b045583a2c2f160c4b041d87b6c10f64f8cc6d0ca2dc79ae338b06fe85e4c12fa081336dd83a7412620970dcd0f1c842d6a1ff567908233c11ca0ded342698c3413da08ad5a5083a2c1596083b065d87e4c2f261ee304f18204c48bae0410667832cc3ea6faa104b88a2dc1262218306fe7ea861002f2a1073882d4416820d250fc08388479b1f2a184008300417660931049083a743f02097d0bbe835041bfa0cf304a082ef42df20df306468219369430801069582b6c1b764f8d049d8f35c189609cb4450839c4c1660921046087e0311430801060082aa41d520b51060c82d041ad21f81044c838841bd209411e6c828b44f71)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17f1056b87bdc3e1e0e8f04278253c1a9e9f89430882e3b3f13a78905ee838f419ee0a350f9482c1c12f608171388971334f13eb8963c4c29750f130d9d4d70ab804cfe5db89b3f9ac545d5c1eb89870682435caa2279cc5c4f5ec418ca0a65073283594121a0bf50406828341b3aea7142c4825341b6e0a8f0fd7832fc16feb8d1071e829755c0209635068839fb0b13abf10fd6af22417ba0e3d50c4bc6242f3ef7b104677c6270312178d046c8e574145e6ea4d0c4c237def620ccec0c4c200cf74a1f630bb182ec59d12fc89052173a2610060bb3067e8254c16a60b730517828d51c22334b058385c1c3e0e097b05bd87dec190e17870b7387f9c1a0eaa111871931341cfa0b6d04ae7f226af360816de44c20043ffac08906a685d34190609b70647822fc12fe1f7f0580832041c060b03064f8397d2aa2a8897d848373b5113a0090bea828fcb23e0eb33b3787f4c1b76522b5488702275e120e6f1db082d6c1d160adb17f0a2dc35e1308014d84a74241b020e4f0bfb8203c14baae0143b0823ddf6130a35046c85cf58a119b09840082aa41d02179106288380414baae01063183a4c5fc20adb07458226c18b61fcd050e674277c128d090fb787efd37e18d09ec84a6fc41a5e172f05a7828d411b269a6e284c8264632236d312288d14bb2130aa906d982cd42e6a09af0fd48317c3e3e1ecf051a82364ab1e6729052285cf44131be098554836cc1392f009059a826bc3f7e0c5f0f8f829755c020ba30bd18318c5fc20adb0b6d8376c1d160d8b0625820ac1b560beb05ad87eac1036084b05fe825f5581208350bea8337c9a1e0d332e1c6b0269eb647673ab38e58c6da6083f04639833c12f608f9073d8279c1b2a0b952626824f42f120bd332c783773e013c0094df887dbc1a5e172f5004d6d9cbb2dc0098beaa6fc410021ffd0b6c827641a02088105578b1fd77e20e8b0525820ac16b60c1105fe9ac84f32a50f0ddf8c34ac3fd636b2cdf8c297541a2ae00d5f8fe245a522ba915f78828d4106a17d540f8ab3c543e2f5f10be7831bc13fe0e9f04efad04535c20a5d28cf7d7c610021ffd06d9a184412c60ad90b6c82764169e0aaf4c88825cc1b760bbb043d83a2c1b160c4b05f58206c11565a74d0f8c30f41c7a17cec0f8c29fc187afcf0df78e2bc417ba0c3d071e85f3c13fe0d5f074f82364fb4a8e1119a582c1c2e0e1f0704bd82dec3ef60c870bc38341d5422f840c578ff3c525e21fbf79b8bb3c325e3d4f1417887dbd0c2209fec178f75c5d9e1fcf1845f829fc8e72d571301a7b3c719e2acf184d7a18443d7d8cf1ea7882d3d0c2217ceea78c7ff596e2170306378258cb23e0eb35bb882d6c2eb61f5b046d83a2c1b16178b0fc587d2c2f960d2b075587fac15360dbb063d85fac1676094b05358366c1c7654152cba6ddc62ffa0bfd2af78db0c177688914c2083a2c1b166fd504c983a6ceb023e72e5b8e6b8516e30a5d57007cdc61392dd710554836cc166a173504d7822fc3f5208735360775c610021ffd4cb883534169a0a7f239c821b5aae3099b06cd82e6c1d16178b0fc5836ec3d7675ef0759665c611b2b17105d18258c1abe7da5074f6c5c614ba08010ffeab80415b209d9068082204120617030637a99c416b61f5b074585e2c1536094b06cd87f84b101a6718bfe82ff410fa36c307458372c1a123ed8f538c7ff41b661f0304418214c18a60a530729831cc14e60d770527823fc14061f5f05cfa7ec415660cbb055d85aec13760e8b06c585e2c18960a8b069587fac175617eb0fad824acb8720bfd0bef820d41972dfb10f7f9c294185e08d91fac829e415f23472efd8d6d9cca2d9fb185ee830f41c7a1eff0617bdec6fd4e0a3559b075ec63ffa0db34f2887eb5fd621f0304418214c18a60a530729831cc14e60d770527823fc1a0617b306cebf6c4146a0ae54a187f6c6185e0e59071e8375462e66a81055982e8c197616bb260a83a2c2f160a8b069587fac3eb62ebd0bfea46c41552087d06b482a6456966b55150f85cfb23630aa90bea85cfc814a233306b47fac6100283314358a9ac51d62098106ceaeac31d6308015548b04c417020e4f6d98a88434d630dd7057bb04c30d630db70547b04c3756308010554b1cc42f221f9104288314414d20b77070085c0505620a350b9eb4cc305631ed7072c838f41baa578d58a8b2545e2220ba30bd18318c5fc20bfd2d9282b6c2db61edb060883a2c1b16178b0572bad8411360c5b065d833ac2f76cf31052e87f34127a0a1d1a9d82f8c43460a37049b96d9cf749cf31841a85f54166e1f372d0d83434142a556b1a9d71cc75522c1310727b0045b6630d55051a820d411ee0a0f072c838f56822630ee998e8cc55522c331609868cc616ee41fae198c393d802183318554836cc117a0cbd0737825fc16fe0bff06ceb94c417ba0e3d30fd87f3bca6309fd05ad85d6c3eb608db07458362c2f161f8b056d82cec2d760e3b17f087e4c2f260a5d04f1884438263aa915a188216418b20e5904ac85fd4181a279d069582cac2e5608ab07458362c2f160c4b0bb5820ec11960ceb0f6d821ec1b3a08010ffea30c5e86216d90f6c87ebc3ede088105a788fdc1a5e1731051a82b943e4a5d970b97630c610ba98d0fa18cbf849f19b43186ce82175f06194318b9ea10c3c8630dd57fa8b3544a2b58431bf53acd83f06308010ffe82975afa20ad90b6c87b643f5e1f6f0b81bbf4517220ba3049e9bfd42f4e097b064382b9472ba432cf7e8c2f741c7a0b4f3f53828d5f2c26ff4ebe8c37b5fea298d16c6882f7571a2b3d105d1b2f44146a08ad7cb082bb397a30a2f600882e34ec99b3d1855487ff41b66630d3426b0e84da0ec61158f08278dc5a20a2f60088355478069ad10bc989175c0829ed10609835d418160a8306fe82b6c2db6087d0ff683a2c1b160d6905658246c13561fab040d950ec1ce20d0d047c832644ff99ed1840082aa41b6609733543836ec17760d2107458362c3f020acb0fe582d0414920c99073866b461076) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb30bf9825cc1b7649ff043d6786774320db2f70cc5c15b432bf69530cb98652c323202eb0cc297446ed961986eab6e23cc331fad430869867f4321fad35e5ae943f4330991053f6e866d796ed10ed0cc28357ed2c78904c8a07c3943308010ffe85e0419b20ad90b6c87b642fae0af706d785c0d183209650717a9065efd20e61440c63067b032a4190717bdfa41cc20d63307869067efd2f819071e82d3bf0330d91061e831bbb0339fe97bf48f23cf6720dd57448620661b660a6505068f23c982a7b3934789bf542fe6d910fff4c2e7418dedfe984c8bdfa33fd3096506ce8275449ddcfe98b959b0346739f7e9875482ecd7ed21f3d0b5e87af4137a0a770fc78313c12de0dbf06bf85dfc2ffe1fff44f4aa7a4143e093d53c4838f4105e0a355af48319414ca0e650baf8367c11b255cb1388b51036bd3f1e97b74823542daa2711059f82f7c102e0cc90744825ec160e1f28d4f4c25941ac6f0e8c4f4e18442dfdf1e9ea7482e8c1ac62fe104b18287c3db616ff0bc585cac4f3a093d052ebdba4105e0e3d43c47dba6146a08ad4374825ecb7160a2d7274833b30dd3080305838231c2f4e0ced0616828b545d20a435674a6044148a0e890426832a345d30c01060b8245c16f616fb06f382bec47661edcd674c300410060bf907518ec0c1281d4e9cc74a43a561d1e4e98bd387e9c12f60b7b2dc585b9c15120d5ccc74c2f75d71266db05ce824f42dfdf0e9e874ac3a7d712445ae874c2f7521d30e3d061e85bfc14e20d9d2f2d9fb2b7ed30aa906d9b6125d2d208bd065e82af41ce60c770bc78213c1cde097f05bf837fc17fe0c1f5d48825941ac609d506ceacda526d21fced9b4c39641c7a6ddac9b4c23652ad20c3506efb55a417bab8a906ceab5a4d9f6099ed6b4ce50418720be33e9985b44434dd56986ceb94c32ad30b3d5c54be5851c22085d3c4a822b52a920a2d0fb67a5a615520db36cd4824d41a6a0b350b9a832dc161e1f0f04d7822fc197e17bf0fdf82ea43f52087306f7ab3c412ca0d6304ea87eb4bf321ecf59d482365e7520d9d0b9e82175b0d20adb0b6d8376c1d160d8b0625821ac107608cb067587f6c109639410bc987c7c19cad4690fea830d4107e93a9066f751a6100225ed1e9e85f0dfa92091306a08e62ccf35d8698ffe94d6d7f5225ed1e9e9156c2f860cad7ea487c7c15066f4f06a08278c2d9a7306dfd4c7ff42e1a1fd5061a820fc19becda90fc985e4c13c60813054185f0c705a30b5062f8381c1762097b073385d9c4f7609ed12ae7cea618bad3a8d9d4c5e74a131d3a9859ea692327530801056d85b6c1bb60e8b06c58312c10d60beb040d8212c70e5cda98400820ec18760a3b07458362c2f160a8b0ff585fac14d63872dcd4de66caf19d9a98ffe836cd3d520c530529835dc149e0e1f04b28358c13aa0cb3065d83a2c1a56279d06ce920433d5308010ffea8ca4129a0d4d0ba68320c136e0c8f074787dfc16020c81058185fbc12ca0d6304eaaf2a414fe0b9d061e980d413360d9b074585e2c1a561f5b13ce8e5eb79531fad7b9482f741c7a0dcf0538823657152d8a9062c8296468020e8b041d9b3ec72820c9edc54c31753491d8a986ceaa2a4d9f60c9ed454ce50417c6083b051d838ec604e0e8b0bc587e2c3da20dbb04a5829ac2e36340104089072c130a16c506867dca741920d9d4d949647dc8620eb306e7a6104e1e239412e7d8327b36530db3062c829644f3a28c31a0091bd41d16d911065d8ebfb465308010ffebe0a415b216d904ec8375c15ee1ef70fd78340411020e2f04b28358c13aa715b0435831ac14d60e6b04b583a2c1b16178b0fc58312c1a561feb06dd82f2c2fd616cb0fad828ec3d760b4b13ceb38a41d660d9d2af7738a615520db305ee830f43fba0e3d063782d3c1b3a3941339987e4c2f266d91044c826a45b7a41cb0408822b41a120dfd1e79825cc177a1fed058a94ed42fe60e710fa985cbc172a0931055787f54199284291ee99b5c415126b10c214f3b250291f829840082aa5cb9217910fc882b5c1b6e0b77070085c04106ef89104b28358c13aa1fad06cebaf2417ba0e3d0f6ba83254f92e7c9042c830348cb66cfb051b79f261ce27d7ad3e4c2b2c13960e8b062582b6c1b76093b27c67af27e2226ddb072c825641022d8c90fc985e4d9b920db304b9836ec2f760e8b0bc5834ec19761edb4610737261b6617f30759832ec1d160adb21d37972610020aa9406485bc43de209f105478393c12021f0106fba8c4412ca0d6304ea87eb559920bdd0fee838f411ee96c906f683674c61a0a71308373b26596a0a2d054485c1c9c221f5ccb64c216412b216fd0f7e837b5f1920a3b556485e2c12960810d564c20ec18760a3b07458362c2f16179b064d8296c14d609850f769b3ec2fee0be3071c8bacb5993f11177a4b032411eedf49042c825641022d8c9059e837b5f1933941367d85fdbb1931ffd051d85e2c14d616bb04c283a1413660eb30fa18348c6ed5a0c9862ea7d2381930e590414603275892b3495fa4c38f58f11df4986ce9b76b3e93082d79a47bd2610560a2b049583a2c2f160c4b056d836ec1476cb48d3a4c2a2c1d16083b7da4c2a2c10960e8b0625832ec1bb68210e5a4c26ed04218b4985c596e63e693093d75246cd274a92c788e9a4c21ac1cd60e8b0fc582b6c1b76be10fea4c3004100630c104a083ac4598234ad04bd85c8c1cce09ed3df965526115a561319a56952617ba0c3d0feeba52417eed94986f6836756291e949dc68837b41b3ab1495b248207b6293096506b1983c4d09a630d14de9b41b02930c010fea833251c22334b04a082c1c10e217f904bd96dd36c930a7143248319412ca1f4f046cbe9230c93773b36657e92612ca6e5b048f933eb3493082d7524c30041d5226070bd387e9c10ceb01104bd82dec3ef6084d0f8683a341cf60c870bc38341ca335ac49848689e75d7120d2b0b95822ac3dfae449874585e2c1896083b0f6d821ede861d849860083aa42e0a8b89052085bc417e2) (ReplayFast.packedGroup 6 0xb240c8bce85e410ba659ad0bcc2f75d711c179851a830d45fc2092f0657bae24d7361efd2e68739e618020ea967dc8310417220a51072887ba42dae17d70b5b82edc1cee1777579c829c5d8f20e61413c83a44132209d7061b839643daac138c13cc21dc173ac7993e5291e3571b1ec79c63cad7643f5a9478c63cc21641cb20e0d5a9ca8e6328f38479071e836752db1c4799ddebf8e308f309d7046cba1e417460d9d5fdc7a1e7e0f20c370572b01e4f719f0798b828358c13aa9fb9062e87dc580f30d070fbd8219ce8b5bfb9c84c82f749df59fb986ce98c34acb647fae7dcedee4131e177f6a9c6dee63ffa0db366dc8314c14a60c730539835dc149e9db945dc839641c1ac73913ce62ee61b3a48117bf483985077209c9479c9488504b183b986178aa3c1d220b630f7f676e612ca090d0506b57639b73d2b952dc82594121aaf39739cb3ce415fda5b986cead365ce72fab90538b86e418ee178f04bf82bfc76c21fcf6ff487d6dbf320c1ef0dcc2aa57d720a690f6b838f52db1beb98554836cdefd2f6b9049a834d4117ee420fb5ce5b6417baa1f10fee838f413220dcf3b9d9adebf57308010ffe85e0415b216d90f6c8375c15ee09af0737a7e63a57309c97bf483985797209650486828353ab1bcb9840087ff5b1721781056c85b643db20dd7057b826bc1cde170306cea306418b20a590706bace3b173d0b904db822fc12fe0d9d63ccb4b64187a2b2ae85ce9ce41d220a915678be245a5228611040f8358c1b3ac79921996bce6121ab838e79cf7fa4183d8f39fbf4827541baa2a8eeb9cc2e2c6f3aa748f39cc2e75e9b1a739c09cab1638e730d2b0745832edefd20cb306b18aa3bd6730aa97bf483985da720e910548be245a5220d69069583a2c10d6709563cc82e743dfaee50f69ced364169e1ed7047b8373d6a731efd75c4754e6129a0db7054787ebc197e0b7f047fb24e41cb2090d05e7a2265cbb1c939dc1cb9765d1320dd57bf48398413221fef609cc358dfc7181398748bdfa3fc730801071ea2d25de92d8c969a485e2c14520c290742826142f7616c10550bed243f01863986008200c19b20dd905ec82f5c3fae16f704fb82ebc10de0b6f761c824bdf8720a6f05ceaa263f8731fad06ceb826417bad948f61ce30e57f320d9d704c630e615ca0d9d704c82f741c7ac4390ba7690e7cc320a6ee21cc23641522ec410fc26e0e6180208030632829941cca09650506bef6419b20dd905ec85f6417ae1fd70b7b827dc175e086f05b7824bc3e5e0b2f377ba9f6414de0b9d5c6c828d56481a7d984c887e157f32c788fdeceaf642d6e08bf06f7b7fa559e1abd9d9ec85f5c1c5effe96b6c6cf6787b209b705db85fbd1f32aed8e1ecc3005abb20c4105c885b5c3eee0c375aec97f9c11b26c3163c46d7670c220876eaecfdfa52bb30e614eac797661cfe0b9d614c717670c2209bec2ecc3aa5b3b20ae97bf4767661d52f7e904f4838d4156e170f06d782afc177ec789061e838f4137e09cf057282364ab96271129e59a4b35db3094d05db821bc157eb799696c75b661baeca18cb6cc200555b2098105c887eddb5b209654d6c76b67d5b29ad9eff4820dbd5b3170536ed6ab6705b2170504b2b0a64dbb6d2d985db8323c1d1e0d7f0fbfbd46305b3ecd905db8323c1afeee190bf77b3678f1216d706fbb7fa41b1df4d98fd6ae36369b30e59048687b5c179e0b4f0f6787f3c2e9ec798dc6cf6d6543e2c0d9706cb2d643e9e17ef0717837dc106e0def6e8c7836619b2086f730c7036612cacf59066c82f5c2dee0baf0437ae6a42e9dcf59fbac822fd3c31f759840087ff59a320ad90b6c87b641bae17d7057b826bd3f31db598737825fc7d1eff990fe772d6743e2b359045fab3c366b3f891650cb9864129a0bb7064783a3c1afe1f7f6d0cbbe633ab3b4590fd682e7532b2c159066c82f5c2dee0baf0437835bc11de092f63c482a44147a174eccacc38d4156e170f06d782afc177e087f05f7b1e2415220a3d04e77056798b20a914b2ca79642ffeea58cf2cfa9643e7a0a770fc7825bc1b7e0d7f4d2c820bb2cb30b910b6b85f5c2d6e0bb7073b85ddc13ae9a59851eb1e23d4b31ffd06d9a87c558b2fc5906298294c14e60d770527830bd04b34c1505597f167f122d2917e78ab3c59432ee18d62cc37fd7521cc598bf7838bc1c3e8610da2cdace530b217ef0717837dc106e0c1f040f837bd7e9224cecc2cc264446060a9110f187edc15fe09bf043b87afc1b1e0c6f06cea87c57a31ff99851ebb4637f330a35206877e662f16480ccfccc5c0d1831ef99dbcca3e658f32f518c7ccc2e75bfd20a7edbcce5e641c7a0dcecbccfdfa4187a0d91053f71e6610020859062c829641cb20e0d51cc82edc191e0abf0580832041b9ef7e907308e5834733fa9976cc85c3c4f3a172b0bc587b6d2931ed99860083aa5cd32279d069585cac1156cfe9074585e2c1896086b041d82e2c3db6087b130e8a30c3f26660d040987b8cc41a0e611bbdbdfa414a20e5104a8821dc1a6e0e3705b28fcd41c0e090704bd82dec1c4e082715fe79a662dae08f77bf483a454621fa99e94c85bc42dae170f0fc78393c1bee08f7051aa88450621d29993ce834ac2e56e449045570a66129a17b705478263c2d7e177f724c839644f3a172b0bc587b6d88429499930e9796bc933909905eebc265b2920a3d25b282f3c1cc26aa6f44ce2264179da89985b19a134cd4988998748ae343e133d09904e4b1083a1330e3d05e76426735c2d618f04cc300410060dd905ec87f5c13ee17af05b7acc64dbb6e619053782b952c32174f051a823643f0a08c7056385b1c12f61f7b067d8321c1a0e0887042e82cf45681b3198730bf464125eb9a93e5285d3c1d220a6efe8cf986443c5bd1985c7a7463ba3365f5768c6746613fead18f68cc7eb50841ad198b7fbd4639a331fad05b1a1083ea3308010ffebb8658f120d4d0ba682c0419020b030bf7825953c320a7f04ea8358d79520e61488c8b76c1b9d911986d99bf54982a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xbaf905f782645f5f3a2f942ec6ebe75ef20e35055b85c3c1b5e0abf05df821fd69f209cf0748b0be545f30bdd63c470be75ef20e35055b87adc2e1e0daf0bd782afc177e087f06b19fb2b69f3af79071a836bc157e0bbf043f8358caf19f8f9871eabde41c6a0ab70b87836bc157e0bbf043f8358dae72c478c87cebde41c6a0ab70b87836bc2f5e0abf0b5f82efc10fe8c78d7bcc30041006ce790720833641bb20bd70feb85bdc13ee0baf0437835bc16de08ef0677abce50c720859072c830341c1a279d0ba7834ac2e561f2b045583a2c2f161f8b0625821ac2ed60beb041d82e2c13d61edb05b5821ed82f2b9790748a90e372f3b5394a4c824bc15cab17905d18f6cd22f20a6ed8bccce74cc1a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdbf9d7bc838d4156e170f06d785ebc157e16bf05df821fd63f20d55463cabde41c6a0ab70b87836bc157e0bbf043fb17643f5aa5f905f7828d57e9209ced2fcfe3e55ef209cf059eabde41c6a0ab70b87836bc157e0bbf043fb652363f3af7906d782afc10fe90f962ec829c55ef20e35055b87adc2e1e0daf0bd782afc2d7e0bbf043f831fc1b3a) (ReplayFast.packedGroup 1 0xaf79071a82adc2e1e0daf055f82efc10fedbf90486afd255ef20e35055b87adc2e1e0daf0bd782afc2d7e0bbf043f831fdb7f2096504868283417de95d904e7828d5f5f1))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124)) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 77, 78, 86, 97, 106, 113, 121, 124, 128, 145, 193, 207, 213, 215, 234, 248] := by
    by_contra hno
    have : (neg 32 ||| neg 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 77 ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 234 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h234 : (2 ^ 234 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h77, h78, h86, h97, h106, h113, h121, h124, h128, h145, h193, h207, h213, h215, h234, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem Packed34Bank.L0Proof : Packed34Bank.R1.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b32 b38 b39 b43 b48 b53 b56 b60 b62 b64 b72 b96 b103 b106 b107 b117 b124


namespace Packed34Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed34Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x787038740c3a0a1c0ffd81ff06ff417fa021c1c1dc1838083a03fd040e000ec3fd83bfa0fed03f60df6f05f606fe817f407d83bdb06f602f6827b403d83ddb83bb027f403fa06ec1aed82bb00bb439d819dbe04ec08ed007687db07bf60f6c076d0db682db00db70eb606b6815b412d81dfb00b60f36839b019b7829b01bf404da1c6c0c6d811b06bf410da006c1fadc1f580f5a1bad05d601d6c3b581b5a05ac0afdf826b006b43d5a0eac06ad82ab00ab4395a0cac04adc1158015a02fd0f960796c0e58365a0b2c032de1d2c0d2d0296824b004b61e2c0e2d0316828b008b70e160e7e833f41858085b0416001687f303f37c0f98379a0bcd01e60ee6c1b980b9a09cd00e60f66e0ecc06cd056680b3073360ccc04fd02660466f00660fa683d340e98369b05a601a6875341a980a9b8253005343c9a0e4c064d829300934389811fbf803f03134089a084c004d87e303e340f1a1b8c0b8dc07183b1a0d8d02c604c6c03183d1a0e8d03460546f01460e46832340918111b00460f8683c340e18361b82c300c343a1a0d0c050d87df03df41218021be1e0c0e0d03068283008361c0c0c0d02068203000370ffa07fa81fd437e817eb01fa0efa837d017d7827d007d43dea0ef406f586bd02bd405ea1cf40775c0ef806ea1b7d06ba02bac12e802ea0b7c1e75f839d019d414ea0c740475821d001d43f6a0fb407b5c1768076a1db506da02dac13681d6a06b4037de1d7c0d7d055a80ad032d604b408b5005a87cd03cd70d9a059a815f406683a6b04be069a814d024d7c02683c6a0635051a0e1ac1868086a0835001a0feae0fd407d50dea82f500f561dd40dd502ea04eaf00ea076a81b5415a819ab026a006a87d541ea80eab86d502d5406aa1d54017d83550155412a802abfc3cf81caa0655052a0e2ac18a808aa0855002a0fcae0f9407950dca82e500e561d940d9502ca82650065787a503a540d2a0a940295872503254092a08940095c3e281e2a07150d8a058ac06283a2a0d140515f048a008a839f40cf814fb013e070a818541428042b870503054082a0814001587f9071f41fc80fcbc37c818fa047d043e003ec3f781f7a07bd0dde05dee03bc09e500f2876f07b960ee406e506de0572fc05c839ca0ce502720472c01c83eca0f6503b20db2e0b6405bd01b2875903596056401650f320732f033204de8299404c838cb00de06328119410c800cb87e903e940f4a1ba40ba580e9076941b48134be01a41ea5075281a902a9602a41ca5065281290229700520f9283c940e48364b05920192874907af7834901494124a01240ebd838901894144a02241c25c1848084a082500120fe2c1f880f8a1bc40bc5fc0b88038a1ec507620362c1588058a1cc506620462e06bc00c50fa281d102af602bc1b4501a2872f07517835101514028a1e440e45819102914048a1c440c45c0888108a00450fc207c2c3708170a03841d85f02c204c2806143d081d0b0342054280a141908090b8221032f4010a1f040f0581c106c141608060bc3a081a0a050504820082c3c081c0a04bd0502045ee02041c0506028101020161ff80ff903fc0dfcfc17f0017a03f90f9e079ec0e780bf201f90f7c077ce06f81af9057c80be073e60cf804f9047c007cf0fbc07bc81de436f016f30ebc06bc815e412f002f3879e039e40cf20a780279871e031e408f010f3e1b3c00790fdc83ee02cf607b81bb905dc80ee076e702dc04dc806e43d701d73035c019e82ae00ae7832e012e401721f380f39874f01ce436720b380339c3a701a720539049c009cc3c701c7206380a39ff011c0e1c830e408701a7b041c001c814f412781fb381f606f6417b203d81dd983760176413b2013c01d9e1ed81e3d071e81b600b661cd80cd9026c823607d6707ac03ac86d6416b006b30eac06ac815602567c02b03cb20e59032c052cc04b038b20c59042c002ce063c0a3d0fcc808f03e6607981b9905cc0e1ef061e021e820f4007807330fee07ee876640fb81b33816606f74133201981e9981a602a6417b80533f0e4c064c8126407b81e330eee06ee8177413b803bb87b703b7402320e18061982860086438301833c0830103206dd000c0ff4c1fd00fd21be905f4056ee03e80de902f4827a007a61ee80ee90374016ef8737033a409d208e800e98337013743ed208dc00ddc36d03eba0d6902b404b4c02d03cd206680a69e02681c69043487ea03ea61ba80ba901d4836a016a704d400d487aa41d500d5305540154872a032a7f02540454802a43e501e530d9407ae82ca406503a53834a014a4125201281e2981d7038a40c520a280229e1c280c290214820a000a61fc80fc903e486f202f2701e40ee4837240b90139300e40f6483b201b27c159005921cc906640264c119001921f4907a403a4e1b480b4901a48752035260548094900a40daef05ae072481924149006bb0eae06ae8712418900abb81120212400921f88095d83e201e2437101713f01c406c4806243d101d130344054480a243910191381220222401121f080f0981c206c2416100613c3a101a12050904840f04c1c100c12015d05040104e1c081e5d072e819703026040800090ff807f8f81fc06fc417e203f00a5d877c037c40be2025c01f1c3de01de206f10d780578c05e019e204f008f1e00f01f710e2e831701dc61b700b7101b8875c035c702b804b88117402e03ce307380338829c071c7f811c021c400e21fb00fb181ec06ec41762085c1db1c1b600b6209b100d80f58c1d600d620ab101580658f02580458802c43e601e6303980d9882cc406603a63834c014c4126201301e31838c018c414600463e1c300c310218820c000c61fd00fd103e886f402f4701e80ee8837440ba013a300e80f6883b40017787e703e740da20ad002d18734013440f3a08d000d1c3ea0373a1b5105a801a8c3aa00aa209501e51f83940194414a202501c5182e70314408a208501f91c1f200f221b9105c801c8c3b201b220590039de099001910ece87a403a4606900a91014887240367706480248802443e201e2303880d8882c400c47c1a200a22059d048804cec02203c220e1103080508e02101c11060881040204600100fe103f000cef0df005f080f843bc03d3b06f002f08278403c03dc383b801b8415c20e9c069d80b80738419c0153bf81380238401c21f600f6181d806d8416c203601d61c1ac0053a056104b000b0c39381cc206610530064ef01300e308318408c000c30fd007d081e843740174380e8076841b4205a009a1806807a841d40093be089c06a1055080a8072860ca004a1004e87c706c8701900e90834840a40124300900710818802887808807084184204200821800807f041e3a0fc007c1c37801782071d01e00ee0c3638163a05c009c1f807000c743d820ec006c182b000b0439820cc004c1c118001821f4107a003a0c3680168203401d41e0d40054104a08050079060e4006410520809007107062002208210400803f0307c003c082e000e07c3b000b02098100c00f40c3a380d020a8101400e40e0c8004810440802007c060d1c0f01028e048ef008e038086c04160006030e8006808140402003c03838001804140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80105c087f846e330c0b05058322a76330cd10b624ac663ffa376904d182e8c10c60a830fad8236c1416090b04c5836ac1ad6178b0435823ac78320c45110ccf7445a513c198b3c8a0641c4216f905988f2425033080104018b4a475520a45051c8dba42e3e1ef9057c8210c11be09b905dc827bc3f3e0e650b6285d54102a16c106684dba610020803053282294194a0b310f8987c843d8a09ef04dc85ae410861f9f06fc88f2411bd376984008200c7c62204904f78399458522d29052285e14194616791d548210c1886083d19d487d6c11b60a0b04858246c10760cbb0bc5821ac3fb60d93130487ff4124a0af9046f833543e660c2307094cea63ffa3f29054187dac7fa20a0b0b8f820ec19760af906c98237c18460cd50f994eaa6180209a9067385b9c13ce1e7b0bbd82bec180e0d070543833ec54513f298ffe8310c15063fd10b8f82be411be17d3066a82e525a530c0104d48391c1a8e0b470f3d85dec11f6167b04438381c3e0e2a2985a082aa42d5217c11e784b0a618020803051c891242dc60b3f1b248d3242cf23dc9042185ee41682171d18e048f262eaa0d949ee4c20043ffa0bc30f7c82a0c2e3e1f5b046d8282c1216098b06d585e2c10d616c504528334414020b309a64c20043ffa08031aa48210c17860a830fad8282c13160dab0b628334414021f4115e84b5261c8e0c449aa4c3004100617b90b6182d04188a167b1724c79ec1c8d364986008339c13ce1e7b057d8341c19f616a9041082d0248931ec505c98a126175630498485830ea40930c010ffe8200c2e8a291116788e7c47e121eb904dc85ae4168208430fcf859ec17861e7b068385aa43fe2083d0f6a8bf841ad60b6b05058242c3eb60c3b055d82a0c61130b930721822ca7e1308010401829142f0a167906518210c1886083d180487d6c11b60a0b04858246c2f16086b04758f0244c13171f1d04c229416620ca10490826b278133bb1057c82aa411be1f89066a8d44260131ffd05418ff442e3e3bb115f887e2415512bf1857c8237c19aa351115388d7c63ed625f18505832ea73e30c0104d48339c2dce09e70f3d85dec15f60c07068382a1c19f634109e78c7c2440212cf18b89829941c1a171f1d58829142f0a1ef9057c8237c77620aa90b5487e243fe235110fb5823ac1416090b0715835ac197608db1a38879ec17ce17631538c7ff418860a83041e85f4c3e65347186008200c2cf60ce705a08210c2e820a890621832e44fc13bb186008200c1a0e0b070b83879ec1af6177b0b3d8221c19ce09fb070382d0410860ac31d884eac618021ffd040187ae4137216b905a087e7c2cf60cfb0f3d82bec1a0e09e70b548210c3fe20bc317f0835ac16d60a0b048587d6c1576083d0459884c63ea60a829f18cf0c444612e318b918210a6c6309a904438371c54631fe90f7a8369244630ab11c184f0c61c0e177b0b83890c619920aa89c18ce6443ee128318673879ec1a0d203185418ff4618260d930652820ec14161faa95e8c20f454a133d18f6a8bf8247a31e7b06e34f7461c8e3f411ae8c79ec110d25d184d485be419620c4504b88d9441ba20ce70b73879ec2ef60d0705438f34615522cd185a487fa269a309d1059f493463e3a31c09c68c3004180e0e071740879ec2ef6167b067385c1c1a8e3651055485aa4188a08210bd082d0272a30e430b494a5461c8e178498a8c7b8c2d2521518f3d8339c6ca12e5185fc8210a6ca3080305b18358c10852a51840087d6c2db60a0b0445836ac12361edb041d87c2c1b5a0b9305c082f043e9a1ec10b6287b8a67231ffd05418308c3e660d330f6a8334a7323171d059f4a6462e3a2b8098c8cda441b252191841d8364a7d230e1d15c082cfa6d231ffd06d6826b42e9a0a23054148a462df20c449e48c5c7c14ca08a49a48c3004136216f904b882d0441230c071f88c79ec2cf52f118ffe8368c3f460a829d88c26a43da20a2104b887c242d621fe89a88c59e415f20d95046f4a446180209a907238351c168e1e7b0bbd823ec2cf60887070387c1c7e823411855485aa416821f090f68880463fd20b9904b84bf86147216b913f0c20543f3d3be18f54832cc3e7a08bd06fe4f786155216a90fa48978619121fe89cf0c20043ffa099106c88e20412ca2ca11d3082e0418160e0b068587c2c1416090b05858222c1c56172b048d820ec1c360bcb0b6d8ca846d42091d04b18364c1726316106018250c185a30c098b0c7ff415060e23064282a1415aa0ab89d30c20043ffa099106c88e20459420b8106058342c3e160a0b05858222c3fd6091b041d82f2c2db632a1048e8258c1b260b930b718da8415060a231860826b417ba0ccc9b50c7aa419660db305d987da265431ea90bbf824fc3ed12ca1840087ff4109a0c4d041f826fc680230c105058246a6e430c01149085aa42e0e1f070bbd823ec1c0e16a7047887f041ad92921860085f0418423e21847888f041ad9362184d4823c43ee20bd1045887fa244430c011be082aa42e0e1f070bbd823ec1c0e16a70fb882e8412d937c18600826843f422bc18fb8825b447830e071ee0c5dec154d2dc186008301c1a0e1f7104d082aa26383167b05bd879ec2ef60c07068382a1c55830aa90b54826a411e21f71058c82e643fd138c1844e85b341ad930c1848e8258c3d593f418600826a41a8e0b470bbd823ec1c0e1f07055485aa413420b4904b882c643fd131418464827e4155217850f83823ec168d3a418600859ec118e0dc705a0835142ff20cb106d24e10610060d070583879ec1af60ce704fd8210c3f9a0a2095c0c300413521f71047882ac43d62258184e882f4453030b410ff482dec7d03177b05434ba0610060c070703879ec2ef60ce706a3829142f0a0ca305b18210a710308010f54831bc1cde176f05c087da41a163b01858582f2a56030803064a82c5419860de504218209c11f61ee69480c200c2cf61f7b067d879ec11f60afb06138209c13ce0de504218330c2e293401840087aa4181609cb05c087efc3ed1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x171f04f7831bc7bea0d7904bc89a341baa310c9346c200418021ffd06318e0942e0a0a8305058236c2db60dab04858222c2d8a1ec5043587c2c2ea21f1305c082cfc2d4a1741044e838c41682209106b84c43618020803120685d041682167b067d879ec15f608a704f38210c71820b3e9206c20043ffa0b81060587c2c1416088b064585cac2db608110541834e42d093df586008200c65ea0d070f83879ec11f6167b067385a9c1682084305e687c741ad932f5855485aa43f1228f511ba8365461aa08de947ac300413521f55056a8237c3f3e17491dbac22241512298099bacd7443fd12375840087ff43ed608eb06758282c12160b0b0b958236c3f160c6b04528329416620921060982a1458eb0c6305414d1d6180209a90b3c8e6d4666a1f65057282814188e0a470f3d835ec1a0e097b064382aa477aa16a892dac5a24168139b586008200c2f42086105548341c3e0e1e7b047d8311c19ce16a704218ccd418ca1f6505728301418de2b3504d182b0c18da0dd5070e88f52566b1f1d04b64ccd668aa0c6f04b2837541cc62634929ac26a4155216a90ba487c243fd13e35868382aa25c6b0b410f8e8dc824c6b335505c78e354180e0e070f3d85dec2cf608870b838c0d2506b3fd90f954c0d61a7a0c0104d482aa42d5217a11deac2d043e1233d58fa487fa247ab08010ffe8200c1c4208050bfc8210c2e3e0c431fe882a0c3eb616db05058222c2e561f0b1e6ac2a146caa08849a6ac2e546be21f329c6ac7c747a2928d58505820ea61ab0ac9069e82aa27eab089d17aac5f4411e13755860985c7c76ab1f1d15aac26c43ee13355840083564161a1eeb06f58282c16160c0b045582a147cab0b610b7082e026cab0cc105c04995615920aa89d2ac200c2e2608430fb18f15619ce1e7b05f34d15652ca205504c28d9445d023714902ac9594492a2e950f6a87e7c7b2a0a45121282f54171d3d959cca82ee43cf60c071f8a4e6561006167b067389a5410862e9586fc8335411bd2695860085ee417720b410fcf827e42eaa08de9a4ac282c1cb524959cf2828e45c2a0b8f128a8cc527e2b080304218dc5613ce0afb067d87c7465c93315859f822747a2b32e5059e8c7026a2b090b043549456167a38d09c8ac2ee41b723115842182fe416813e158469892625c2b1ffd06ac828f4161a1eeb04f5837ac1416090b058587eac3eb60bab0b5d822cc3e663de505418b564184608df065282be42e3d3de58ffe8ca641c862da50fcf4e7965d020a450723879ec2cf632e51b72c2274167d26e585f582e4c2e160e3a9972c30043ee208f106d08d344168124e58ffe83564147a0b0d0f75837ac17d60a0b058585c2c3eb616bb071d8f59615061f3306118364a4acb0c011732826a252cb0c0104d48268c674a2e658532839942e3e09ef0b7c87be462b22e8105228391c128e1e7b06bd859ec110e1ec705a087b4412e216b104d288d62674b30a50b8f87e8c73492da58f6285ae413dd25a586dc82d02734b38250505836ac5e2208db048585e2c10d608eb0452838c43e3a1f7106038ba043cf60a3906738dba2614b0af90b7c8237c5a4a0b8f06ac82354564b0b0d0f7588c9614161f5b17884b4963f460cd517888b56411b60a0b04858262c1b560d6b0bc5821ac11d60d3d140c48896168216d10ff44b09616821ed10fe2490961a7a22189c12c7ff43f561f5b054185f0c10460ca49be2c7ff4127e091d101c82e3c1ab20c3d19028a5142e3e22c505d18218c15061f5b046d8db161416090b072d8216c658b097d05fe48b16598a0bd505864b31610021ffd0f75837ac17d60a0b058585c2c18161f5b058d838ec1b260b93060982a0c12860dad12a2c5d843dc20b8094a2cbc1414c62e4505ea8a9e25c8b08010ffe827bc430a1785051c891242dc60bd5058687bac13d60deb05f58282c12160b0b0b8587d6c1b160bab058d838ec150616c506c98288c19a21f410f6085ab2430b0e470f3d8231c1b8e0d4504d8836942f4a0cf50ff18237c1b2608d51c42c38ec161a30858b8582faa410b1fe90b588d8c25e0b08010b3c82be411be08d5058687bac1bd60a0b05858302c3ed60acb058d8365414920b810f70824a41b820a6306d64c81610060a650732838342e3e09ef05318a9e42cf216f90f7c82be462b208df1bbc85d043da2219906038281c1c0e1e7b06bd85dec19ce09fb0f638351c10860a4506218230c15860e25051087ed43fe22d590fcf8282c1c560d6b065c820525ef33e810b734dde618021ffd040182d0419f60afb04f38210c18862d5905058396c19760bfd0f9985f4c12fa0a831d3ccbf6410b52a79975c8a1e42f0a09b90b5c892e4797220b90fcf4a1e6180209a907238351c3cf6177b0b3d837ec110e0dc7070382d04196209710fb88fa641ba21fe904f687b2418c12eb98f5c87b442f0a0d470bbd8381c433122b986c48288279730a390b5c8ca643f3d24b984018210c57322e38985cc79ec180d20b9840087ff417860a830fad85b6c1416088b0465835ac12361f0b19e8838241702176104d685a841c512e3984d48200c10863159057385b9c19620d7b0bbd825c4178e0a8706e885f1454612039849e8ac627fb3090b05d54bf66121608da9becc36e4177236589decc7ff47fa20a83040087d6c11b60a0b04858246c2f16086b1d0448766180208030b8985be43df20b410b3d879ec180e0e470b6382f9c12e20a450bb18269411860c249facc26a4180e0a070f3d835ec110e1ec711acc7fa418ea1fc496acc7ff43ed61f5b05ca8a5662fa60a8298acc300410061eb904dc8d9661682265984218e96619f60afb04f34c966180209a90bc28391c1a8e1e7b0bbd859ec1bf6088706e38381c63320b41065888e6257330c0719ccc79ec19cd239984b887dc47d320dd10ff482d2413da0c6098ccc7b44433309b104b84fa66135209710432837443dea1fe8954cc381c11e132998f6a87d4c49313c99858582c6a59330a831a4cc282c3eb5249984598e266182a0abb048582daa4133) (ReplayFast.packedGroup 6 0xd9b05ad8968e177a0dfc9cd1c7f4c166529a38f3d8249a63470d890f8c4868e3e320b071751c35ec130d36a3850987dd42d493aa39e51826a2554709a90be883744794716ff0b9f87fa26947209d1faa4928e113a08f09c51c2dfc3efe0d3f1051c827453213f2386008221c150e1e7b0bbd8391c16f635829191c28fc10fe299105df4d48e1cb2095906ac8d00414160c8b048d87f842d5936238659820ec74470a0b17814a88e583a0bfc9911c32cc14ca0d0d05fe827cc48470e130bd987f6c6047090b05dd4808e3dca08149fe1c20ec1c760a0b0b858272c16b62c1d0bfe48f0e13520ab304d887c7411e21e8d0fe285ad4168921c384d882a7a7d870d0d160e8fd0c1b2526c3870e82dc43ee217d10b9f8827279870a0b04654b30e3d520cb3069a85cd43e6a1fa914b2881527e8728d504e54bd0e692a0bfc9ba1c37443fd1274385bf87c743fd92b438514824a41a420b809ea1c3004180e0e070f3d85dec2cf60d471ac14850e100631590421829145c920ce69d21c2914188a1ef918ac4890e18020e4706a3879ec2ef6167b04438381c4705204384bd82b741af617669bc1c2e441b7d27839788828f43eb634950bfe48e0e1682209d0f68825c26b073d1d05a04960e168217b904214a60e172217f698c1c827412e1218385c882644189d2e83871a87f541b1d268386bd87b1a75070a250b8687e9265071fc30bf948a0e1c220a0105084b20e1ac20b809a41c26a411b20b190b544a20e3d5217fd1041c286412513f0386598bc0e1b7617b29b81c5c4c114e0be7119e4ac0e67aa0aa89981c2b341ad923038566831b27a070c0104d48229c2d4e1e7b047d859ec110e1f071e6882d026c070c0b068587c2c14160b0b0445820ec2f7616db15f64900e10020c0b06dd82e0457da0921183e4bff61896094b05058222c3eb6391c99fec5a9c47fb08fb0f834f7f63fba2d5d1afecbef417f925fd8ffe832cc13aa385d050585cac3dd6083b0b4282a1417260d9306a18388c198a0a8305868336c1be62d3c987ec229c41fb3f1105a04fdf63ffa0bd5051e89df611663b7d872187b8a56fb1fdd1f5e4cdf6165a0b4091bec396c16b60a0b0b8587d6c1b760e3b1e9e4c5f6180208a70553879ec2ef6167b04438381c6c420b40913ec36f4176a0a09068c4d1f67caa0800923ec7da470fb3b01066d4a1f6142617b2983ec31c440fb093b04458252a5f7b1ea906598272c1b7624bc95dec200412c20ce105c04f6f63f4e0d7b06534d6f659a20b4092dec5e9c737b35d1104e4a6f6100208e1073082e027d7b1ea906598302c1a160a0b05858396c179617bb16ae82ff4497b255d0fb44e2f613520b3d06368dcf47e7b1759046c87fa26e7b0c01055485aa43f4225b4999ec37cc1619233d8fb1835b27a7b2f1115f64b4f6161617bb0bd9494f613e617b29c9ec7da414120928989ec3324165a16dc9f1ec35ec160d2e3d865985f745e220d93151ec7ccc647b0af30bd9488f610021fdd0494838a41212084905c04a0f63d8e303d86bd8251a407b0c9d05ce4ff761cb60a0b0fad8f5b471b93bdd97d68319a57bb0d4706224cf7644422b1c91eec396c16b62ddd850585c2c3eb60dbb071d8afb263bb08890b54487761c52169905fe4bb763d9a0db904c48288275bb0c010522831141b723cdd84fc82d0259bb0c010b4885c44168138dd8ffe8356c16b60b0b0b85822ac1c760a850b4282e4c1b260e231eaec350c15052d5d8fee836f42ff9255d8f3e85eca72bb094b1e2e4a57610021ea90fad8336c2db60a0b05858222c18960bcb0f858f17614e216710fa88234462d9385d840087ff418161f5b06dd8afb414760b0b045585a14150a0939069c82e043ef20a8292cec5f4419ca0c25051287ed418f13e9d8566829b25d3b0b41055889a76125a1fec9d4ec7ff418161f0b05058222c2e5616db0b4282a141a720d7905414827613521f59066c87fa26e3b1ecd04e885bb2763b08190ff44ac76180231c11b9082d027a3b1eb905224b47617260d930b718b872723b0dbb049d8afb2623b0a0b0fad836ec57d92e1d8ffe832cc18260a13150ec2a0c643b17b3066d8f076161617ba960ec7aa41cb209590fb44e07613960bcb0fe58282c1616088b041d8336c10f62bed8ffe832cc17260d930b718d7b6150625ed840985eca73db099904be4a7b6571a0a8298f6c2aac11161f1a9f76c7a8461812eed8ffe87bac17d620ed050585c2c1a721f5b071d82a0c18260d929c76c26d41c720b0d1076c7bac1bd60a0b058587d6c11563d6d04424cdb674da0a3a91b6cd2643dd53d6d8ffe85e8c58e9356d8522821142eca090494b6c24841701316d8fb4824c417013e6d9a4a87d6a5cdb08750f8c4d9b61ab61f331d36c2c2c2d752a6d86e68288264db0e3b0b8582d6a78db16bb1636c2c2c1ab5346d844282c842d09386d863a8289250db0ae505224c1b614161fab0f524feb61ada2fad8f3d8229a6f5b1ea90659834d4166a17350f9a82b5c3dae1f77067b85f3c105e083f061f832fc157e1fa905348d1d44a9a09a315a6831bc12ca27cd06ea8e2b61802080317968f8b415513f2d8b44828825e5b0c010fc48c4b42d52168905a08995411be392d0b8f87d9449a1392d8f3c88dd41b29312d86008200c7c5b0d070583879ec1af6167b0673827ec168208431a6885b0c15862fcd05104a0b611860ac30f76480b61802258104d44bf361802167b12da49f361c420dd505588fb343eca171f1ce6824b44d9925cd860582e02739b1f8904648237c3cf2314c9f66c8b342f5a0cc91366c2aa418c20d070f3d837ea459b0c0104018b7043ee21e7b07038339c2ef608430b8382a9c15860aa90fd0831b2569b0ae51b288339c75521e7b1b728b7024a9b294d1c264e5361af23fd094a6cc9344861314d8400836543ed608eb05058242c2e560e0b1e6a4c9361a0e1e7b06fd82ac419920b2d06304e1361802238d12688b8d2409b08010ffe85de416f20a8305c08ae362db6338d844587c2a471b0c650fb28339415ca))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x83b061d828ec1c760a0b048582c2c2e160c0b04e587d6c1b360b3b0565822ac2d760b5b0b4282a1477c21ed918ad8fc0c3f26085305994b56e113a0d9112adc5aa411e2295b9dc985c1a62b70cb30b5987bcc17e608f50fba82dd41bfa0bfd06ee8ce6c7f36385b051e8265a70b71ffd15cd82a0c3ef2361a9fcdc20043d520af10b78820a42d6d2b9b96cd87ff267371ffd1acd82a0c5b37174305994d66e3ffa0c030fbc8e46c5a361f910b4b85e5c2dae0bd7069b8235c1aae0835056c87d941362289b0f8e8c46a51370c0118e087dc4180e0e070f3d85dec110e1707198dc2aa44a6a08c905a04b46e3d52361b05d4882aa7237211b06c88c46e107a0836908dc20f46c360d9105fb4d86e10021ea905c087da416720dbd1e0dc334c16652c1b840087aa43ffa0cb313b582cd459d626eb041d828ec46d60a0b05858240c18161f3b045585aec2d0a0a850f9c85d0c17020b791cd187bcc166526eb86598364c1be62f7318c58ef844fc52ceb840087ff41966084d062687efc53960d9306f989f8c6315276b86598c32c3d6609b3173548dae10021ffd041d828ec14160b0b0fad822ac15061ed90b424b9ae3d521ffd065988f2c7e5609031fee8c6ac10760c3b051d838ec1416090b058585c2c70ba16eb045585aec17d61685058685ce42e8617b5048c837f42de60b3298d5c7aa43ffa0cb305c98364c1a8609f30b42837f43e5608ab048582c2c1b360deb05868246441570a9d05de4fcae10021ea90ffe832cc68962d0b0f6c8276417b20881050585a141716174b04e5830ac3ed61f2b04558242c161609db0525837ac14760b0d05c98364c3dc60af304f98284c158a0bb505ca859c43ed2173119e5c25241b3123cb840087ff4109a0c4d07018c72c539738cb051d4c72e17263acb0b4282aac11161f1b1dc54eb2e49960b0d066287b8c13b6090b068d8ee2a49970deb1c65c2c2c16363b8a9865c7ff41966384b15a585f3c3e5e090317c54ad2e3ffa3fdd1df08d12c42960a0b0b95820ec2d0a0d4305c94852e3ffa0cb30fad836ec2f6625931de9837ac1a860b0b045585a1268971ffd164c8b42a70971ffd0659820fc3f7e0e0317c5c5ecc5a16278b8505836ea771730c115c5c3644137d338b840087ff419661ed90be787cbc2d0a3a230b954c62e3fb61f2b061d8d5ca5d170b331aa9832ec157616bb0f5d8282c12160b0b0b8585f6c13b60deb051d832ac1b26168505428384c3e4a3e0b05864cc2e10020b4b05b58c5ca5a17172b0f7587b6c10761685058682e4c7c170cc50f714b82e1aea17949b05c3004135216a9055485a2419121f4906648a60268170c0104d48339c2dce09e70f3d85dec15f60d070543833ec2d520aa90fa4833246de61fe89af9c5a24191235bc9cf9c2b34717929f385a4836c418b121f38f3c82e527de70c011dba826a26de71f0905a049bce139636c506e54abce13520c070703879ec2ef608870b838c7743fd128f38ff887a24142a175e9fb9c228417012f73872d8356c16b60a0b058585c2c2fb608ab071d8d5ce150a0d930f928384a52e7177d062c4c5ce182a0a1504e082c225ce70a0b06054d9ce3d320dfc9339c2ed416193a738fb088a4a54e70a0b1939c7e6c12f9227384858216c12f92c7384008330419712473860a8285413820cb89839c2004150a0cc104424bece172a179505bc8392277670a35059985d7c197616bb050582c2c13960deb1b50836d4161921b392a28a20a7d6709eb05f58dace1216170b04ed838ec65671ee305c948ace12320b0c9e59c28f45f4617329a59c3514174924b3855082e0271670c591459c7b24168130b3863082d024167346d04004fcce172a17de9799c282c139537338f3d8cb4a4e670cc905a04ecce45c61ffc9599c224412220b409199cb1b415953d33851e82f54145208cb05658282c16161f5b051d8b0ca5c670c1104944d8ce19220d1105a04e8ce181208149519c300415220b1105a04f0ce11aa34329619cbc4417253433840087aa43ffa09d905ec85f3c3e5e1f6906ba831241b293bd392c98f5b44dc933d386008200c2eca0a45062287be42df2258294e9c3734168131d398f18229a43a708870ff44fb4e1aea2ed3862485e526da70d7b047d8349c104e3cd29969c5f1c124e3cd384f28295259a70c010f4887c44168138d386008341c3e0e28930f3d823ec139a167b05a385a9c1cda0a45059685ee4168135538731837541726336d05994c54e2cf60b7b1f29c79ec2ef60d0705438c35454a73f3d04d44c94e12720b390bda4f14e2eaa09b505864d14e1af60c869229c365416ed3853856c8df1250a709b904214c14e4432205391488e90a7f2729a306aa4be4e1aea0b0c9bc9cb64c2d5127939f1e8289a7727177b07034ae4e2d6e17910fdb48e4e3d4e0afb0ba34b64e41fa0d069ac9c7c1c195125938f54832cc1a6a0b3505864864e112e0d729f49c37943e292e938bb28cc4a6d273aa91b2849a4e10021685044282c84452709e105c04f24e180209a904f8837c419521eb69449c200c1a0e1f070f3d823ec19ce0b47042187be418893313857c8311246270c0104d48200c1c8e09470f3d835ec2cf608870673827ec16821fe9042187b44179a22b89109c2e441a5d3c1385228a0f43f89341387038a98c2ef61ef915ee4c04e413a0dd104b84ff8e1cc60b6e97f1c35ec170e0c5893f1cc08c2f653be395be8d1f47fb933e386008200c71820d6d04b68210c3d9a172d05a04c78e3cf60b6690f1c278c13720a45141e820924dc7080304218850c42c60ce69171c218c17460a829671c35ec3f4d34e399be839b249c70e0715318f50c2ef60bf915ee4fd8e1006088705438fc8c3cf6177b072385b9c148a0c4504dc8b9424ac7080304f185b0c184931638be88c60a42c71e7b0b7c8b5225cc71e7b0bbd8301c150e38a29531c200c180e0e070f3d85dec19ce0d471bd18210a50c71e7b0bbd8221c1c0e38a297d1cf1b417f937a384dc829124f47099b072d8968a57470c3b071d8242c2e16) (ReplayFast.packedGroup 6 0x17d11ae78d0bc14720cc105c083884785e0b410b4485f3414421efb04fd879ec1af6088705038e28a785f167b173182dea685f08850ffe832cc2f6627cf11e782a0c6c16177919e749f3e1666360b05e98cf3e106a1ede91e7c7d4c6c160a35072f4d73e1a0e28630b834e73e107a09be94e7cd82c2e0e177b070388c8a5d9f08010ffe8c83c699e084d06268380c137e2fbb18604d33e3ffa3fdd10a782e4c1b262f4f06018db5a5e9f1ffd14cb8350c2d0a172b0f958282c121609cb06cd8d3dc1cb20959041e8ca82429f083b051d838ec14160b0b0b858302c139608ab058d82fac2d0a0a851bc78396412b232a1116b89bdc46d5378f84008964c751e2df711b5834bc2e721f39067282b641cbe0b81051a825e416f21edf10e185c7451353a8f840087ff417860b230fbc85de41af20b81059c82f046182363b069787b7c1cbe0ad90be8820d43d1216a9068382c1c3cf60d7b067387b1c4b6d310f840087ff414c2320f16bb820bc1c5e240f06974c83e10021ffd067b827dc2fee240f9fee8b7dc18062477193b8282c181623f7051d82c2c11560b1b1bab48fde172627d706c94b7de3ffa29971fbd89bdc172634f706a18b0742d0a23db04e549bde10760a3b050582c2c181608ab058d8e95a69ef1ea90ffe832cc17260d9306a189f6c2d0a09f306f9822ac1bfa0b0b05de837ac45652d77840087ff47f6e084d0626820fc160609bf18608246c141609cb160e8b06a64ef1ffd0b95820ec58ef0a8507118364a48ef1ffd160e8fb0c13960e231c1d4fede18020911044882d042cf60b7b0f3d85dec3f0e16c706638dcda4b6f08010ffe8200c10760a3b050582c2c181608ab058d85a14150a0a39059187de417020b3905e08c3041cbe1fb51f9bc210c13c60e249b9bc20043ffa35d71a1b820ec18760a3b05058242c16160c0b059d822ac2d76168505428f0dc532e0d230fbc82e0416723c1a9e1bc7ff418062c1a9a1bc7ff419660b9306c989f5c180627db04d9837cc5cd527d786598facc532e1ee312c98204c74461eda9aebc7ff41cb2095911ab8a65c45ae0b9306c98db5e3dc60e2304ed82a1412161f2a916bc20043ffa083b051d8282c16160c0b04e5822ac163632a11babc9a4c150a0b230fbc8c7ec618123578ffe8300c18863257041d828ec14160b0b06058272c11560b1b19508e95e4d26269705424c95e3d521ffd065982e4c1b260ae306a1896742d0a0b450b9582494141609cb0bed87da413660e1291cbc383c195e1fbf124b820f42efd3997863a87fa2532f1ffd054188dac3eb60b9305058c8ea4d2f08010ffe87ce43e863eed05c04f25e400e360a964bc5dec1c0e2990924bc200c159a23171df08d69c7fba0c4305308339415b2089d1d738fd52462f0803052c833942fa20d91044e8fd54180e0a070703879ec1af6177b0b3d8221c19ce1ec70b8382a9c1ada0c6d1cf98228c151a2c0704214ff9e3d52080306598a39c3e7a08bd065787efc3dfa3fdd11dd8d69c14c2177f06218339415b2089d1faa82b3475cf0c070703879ec2ef60ce705538210c1ada08a306364a39e10021ffd12038ea9c13ee0e2f041f82c0419020e0304df8b69c14b20e5904ac82d6468020a0b067285f441b22089d1faa8322c2e56083b06038281c1c0e081105c9879ec1af6177b0b4282b8c2cf608870f6385c1c154e0a391cf98f69e151a0e2496d3c89ec6b4f095b1b5982d6a734f090b04ed87b8a634f16e71a0585dec150e2a529b53cce64114d26a79cf687aa2754f0cb310c38ec9c12b23ec3160e8272c3f960a0b04458266c1cb6087b1793c2ef42f6609f30f7e4ec9e3d521ffd065988f1c1416172b0f758266c1cb61edb041d85ff417fa0b9306c982ef43dc609f3048c8300c1a8617b305868221417761f25048587f6c1c253fc7867282b642fa2089d1faa8af1e3dda33c796718281a478f1ea9065982e2c2e9609cb0615834ac14d61f6b0fad836ec2f66374710bd82ff412b60b5b0bad8242c2e16088b06cd838ec2fd60bbd06c98246466793747840087aa43ffa0cb30bfe8ff0c12b60d5b0bad8ff747c760b9306c98242c1616088b04f982bcc1be60a13040982dac2dd6168b045585fac15060b0d06a18390c41660885040885cc419f208c11ac3836a41b6a16e517d94d61e3d521f690bda836642d2a0e1490c3c7aa419660d35059a833dc105e1fa9049f82b345e0e0b0d04f585fac1216088b06cd85d6c7e0f0bbd0bfe4bc1e10060a59067285f441b22089d1faa8301c140e0e070f3d835ec2ef6167b044387b1c2e0e0aa71c5e835b418da0a8d04518e954580f09e30b6183892480f247b1e3d8ffea500f1e890b548801e52b629909ffdc200418161f5b1a7d887ec14760b0b045582c6c4d260a8512fdc36b4135a1ea118fdc2f04170121fb8ffe82e4c1b2624fb05858376c3dc60d4304a189a4c63da0dac9a7dce9cc100124fb8ffe822ac18360b1b18dd89a4a7ef71ffd04cd8366c2f360a0b048585c2c18161f2b061d82f6c4d260b9306a187b8a62f70dbb10bdc7aa4196617b317de827cc17e609191c428364a44f72c7b1e3dc282c5b752c7b85fe882ec7e05247b840087ff4109a0c4d070182ab45f770d1b058d8242c161609db051d8caca47773fdd04f08ecea5b771ffd0f6d820ec1976277d05c94c6ee1a860a8307118288c60e626bb866682ab275770cb3049f8ca847d8609cb0fe58282c11160cbb043d8a8f261770bc106d6482ee196609f30b798364c66da1f329d9dc20041cb63fdd0505884ea7a771fb5051a87ee41629253b8448825c272770cbb04594a4ee6c16313b99fe831b242771f6112e64f8ee1cb6203b1fee4d8ee153e0b650ff74e8ee177a0a0b04cd4c8ee3db61ee2911dc5c742fa21770961dc22446331343b856a87d542f3d383b850585cac1509303b8516831b240770a0b06058aef25fb70b1d06b64df6e3cf616c693edc7ff41a86168510a588f6e1416172a9eedc7ff4543a0cb29aedc2c2c19b525db871488ccc17f929db840087ff41966)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe29144185a643ed17e618be883892bcc3096512fe94e029cc31f332d30838a2acc308d30684822cc12525a6184dd8222c3d954a61851682b3410d95261959983002c4c30b1d2130c28b412d97c6184d882dc2b8c30c0104d4839441aa20a570fab8255c11ca16b90fda8f04a90c30aa90b5487d2419923ef2a030c860c1b220d6eafd0c32cc15e6173105ca8cf2aaf430c0104d48200c149a0e4d0feb837dc1b7e17bf04b7839b415ca089d1f108229c17a23374aad0c7d6c19b60a0b05858396c17962a22a4d0c7ff42f863282a8d0d4a042e7d61a1840087ff43db20dd906808ec629d43168906448f40aad430bb5046885b128d4308010f5487ff43d020981057885bc415060a291e6187d6ab9430c870b43835ec11f60bc705638d2ca894308c706e38d2cab1432ea30f8c5a2861a0e1f070f3d823ec2cf60b471d6e5fc86ce421f71047885ac41962202cab90c938c7ea9672186038381c3cf6177b0b3d8339c1a8e33d2a990cfd8c49c6209d15c05f4862f766e80ae90c2cf4151d6d21859e8365a9a431ea906598266c1cb6083b0bfe82ff41b2609f305de85ecc1b52227305dd5f886127a178eaf10c24f4189d6e218ffe832cc3eb60dbb37408afb42f660d5b1ad382bcc16160e430b5d834ca844317fd1fe18396c12b60b9306c98282c1216089b0fad836ec3d360c9d0ffe832cc8f8235eca010c282c1236083b04d6836b41b260a230ba69ec028f831ffd04a18390c1b396bc18f54832cc1b2609f30bd9836ec17760a0b04858266c10b60bbd06d4825f28b830c0104d483904128209f106f882fc42fe209e906f487c3c848217fd04de91d0417aa093d0f5b5eb061b5a094305c95ab061006171305728264415b21729068382c1c3e0e1e7b06bd823ec124e0ce7051382d1c102e36512fa0825542f0a1f2305dc85d8abe8308030b89837e4130a17630661822528e830bd5040187adc15b208a9068382c1c3e0e1e7b06bd823ec124e0ce7044b8259c168e6e410f6a835dc1baa0cd5043b85ddc15ca0991062292a0414896e41840182acc3daa0cd506bb85ddc1cba0ad30b69835cc108616f506518315284830e5b06ad82d6c14160b0b0b85836ec2d760e3b05c98364c3ffa0cb30bd982bcc10267b010721834cabf031ffd37c0cb1ec1416083b065d82e4c1b2608b30f998390c18467b00b9c0c288c135953819fee889eac70316b9058a50e0614ba0acd04075760663a616dcb6c0c7aa41c320bbcbac0c7f2c51061f68b2c0c5b04170145818f54888f472795981872d8356c16b60a0b058585c2c3eb60b1b071d8c642dd030cb3129e82ff2ed03083b071d8ff0c1416170b06de9aa0616b635fca540c2ee41bf20842a940c2b345fb56281840087aa452ba708115f6836ec2f76087b050582c2c11160c4b068587f2c78b97081840087aa41076093b05058222c181609cb1cae5dc061966570192f68364ace030b0b13ef51c0615c22c82bd80c7ff419660a831eed87d6c13e62f42b180c2d143f894301868290402fa03092d05588af02da030dd30bf95340613520d6d1f108229c154e0dd10f3d85dec110e0e070ff4984063d621f70a080c24f41cc65600af00c7ff4137e32a11c3e82a0aac033fe711cb8957c159a2edf16ff827dc1c5e2cbea900c5aa415520c8916685f00613ea0d72ae00c31d4d8030c891dff53006196617b30f71836ec14161edabc00c2e4c10760e3b050585c2c17d6362305ba82c34707e0db517de49ffe3fd23bff8fde87c6257ff09c30f694cffe675e23ff85be87fa27bff17b1062c4b7fe180209a9163f827c41be217f106c88bbfa7dff09e304214bbfe6efe0ca9058387c1c1af608fb04b385a9c102e095d044e8e3fe100617130636835b411460cc30fb14ddfe1006098d06c682a34146a1f29058387c1c1af608fb0f638259c2e2e16a7052e825742f7a1ed306618270c13c60d6d04768389258ff36bf050585cac10760b9305718c6fc14c23bbf165f4defe10620b4093dfcd74454a53bbf86008200c2fb20839067282b642fa225bf9faa830944d060a0698dfc7ff464ee168506a18a65a6d7f0dbb065982b641b22323f067985eca797f097505864b2fe1b2234bf840185c4c19ca0ad90be8822747eaa0c0705038381c3cf60d7b0bbd859ec110e1ec70b8382a9c3fce38bd0636835b4151a08a3160387d8a4c7f0a2d149d4e8fe145a2a3f858e831b2647f0ab306728fd546bbe0c0706f18fb7a707f1ea9071d8ae8c2e160beb05ad8e3bc161927df8f54837ac17360d5b0586837f45bbf091905de4d77e15660ce51faa8ff1c180e17bd1f6fc79ec43252edf8f5487ff419660d350b9a833dc105e083f0fd48bc1c4b261eeb04f58facc1416090b0fad8ef4c1c860ce5056c85f4466161f9f0f44828d45ab5255f98878bb3c739e2aaf05c98364c15c61fe3041e8897a74bf2c1d152fc32cc65de17b2912fc2004180209a90ffe8200c127e0d2f0bfb8a87c14b20a0d160e8272c17960ce50be88282c16160c8b0b95835ac1a160cdb14c88301c140e1e7b06bd859ec1bf608c706e38339c108e1ec7170f859e4160a0b21071182e041506174104608310c1c860b4112ce8345410860ab1045682d141cbe08650630828d42f322af2970fc221460e60a391ed38a6ba543f286f056c820043ffa0cb314778282c2e560d6b0f758396c3db60cbb0442882cc3dc60e43197785ecc2f760b0b068582e0411820ce51ae78d82c106a0a350f6f8397c16661e95070a4cbbe3d520cb306f9827cc161a27a31c77c24641bf928ef8ffe832cc15661f5b06dd85ecc19e60813067285f446b9e171d14c882a0c180e0a070621879ec1af60897042387b1c3f4e0d73053a85ef41c4a1eed0be6831e43d120a350b544a1be3ffa0cb306a187b8c3db60a0b0fad836ec6bd92baf8b448e102675f0c0104d4859ec110e0d8705a08a7cc3fd129af860087ec46b9e171d040885aa463820e2112da4aabe10020c01041d828ec14160b0b060587d6c1b7608ab0b5d8d3ec127e0d2f0bfb8339415b2) (ReplayFast.packedGroup 6 0x4449a54496e22f0931671284895c42d0930e5b06ad8282c16160c0b04e582b2c8b015f898616826b2df130a0b04858396c1076085b390482ff2f7132545040056e2610021ea9051e82ccc79660cbb0b5d826ec14160b0b04458302c139616ab0fd585f6c1bd60a3b0f658da841b260b9304cc85a643d320e130586838a4145208c105c082c84114a08c5072252a263d520da9040c87ec4de120c3d045982004197616bb04dd8282c1616088b06058356c3d9621b2b844c339c2dce60898f3d85dec180e0a8710515bc263ffa0cb32f788268cc6121f93042985acc147a0bd53ab8822caa613089d240458c26c212092f20f85f4263dea09f50589828729a130ce70b738279c3cf6177b057d8301c150e0cfb104e9158453216109840087ff483e216d90f6c827643f2e0bb70fe7828bc115e1eaf290482cba94130af30f995c826c9220d92a904c22749012174f04ea822142e5608ab050582c2c1b760d5b051d8364c147a6e80a404c300415ca0b911b288339c2dce09e70f3d85dec15f60c070543833ec413a5bf184788d884a3e14bf18516957c2e7e3089d29f8c2b34607563f186008339411e21f710f68937c611620b40baf8dbcc4135155f1844e831b4114e0aa70f3d85dec110e0e071a51547c613a20b40b0f8c2b3413fd41f185ea925c2fde34c7104d457bc6eee20b55040087ff4147a4af10f6c827642d5e5f51317852bc63ffa0cb32db8925c2c5e308010ffe87b6417b20d01044085d3c186a1ecf0604836d4102a0b6b048582a2c1996095b3168503c6d3a20acd044e8c5f413a23e20bbb8c7ff419667b31046a995c4b6e31f93042985accdae1737186008200c50da0c453eb8c26e43d723114b6b8c28f42e6675719e598a9cc19756571acb8925c41c7a092eacb8d9ec4f4e249718659828f4fce26171872d905c6d0623a22bf38c28f4d8624150b738c300413521f1d2ce8972c4c361467184e88a2caf4e309a90fcb82edc3f9e08af049785d3c17220ae50f8e9674498e308a70553879ec2ef60887070387fa4413a6100a438da744113a08a70553879ec2ef6088707038827411e209d118be59ec610021ffd0682946c43db209d92ed88356c161608ab3ed8c398c11095db1a5a8828f41cc620bb05fe556c6413a223ab2d8c26a4110e0c670ff482df43d620c1cb8d8c7d94162551b1851e91f42c36308a70553879ec2ef6088706c38269c18ce0e070ff48827416fa1eb10bf687dc41ae20b6d04468274471655cb184d4859ec12f60b7b0f3d835ec2ef608a7053382a1c1b4e086d0ff482b3416fa1eb105b685fb2de630887063387fa43d620b7d0bf651cc63e720b80bd98dacc4ba615b319d3c99242d6630ddd05ea838f411fe092f23e89b0c4dda15d3186599af442d666930ba98c3004135209f10bf890e02f26329db1c1f564c63e960d48b498c20043ffa0a3d05ea9b0c42db21ed904ec87e5c176e0a2f0f578373c125e6231073182214417608ab163682ff2c463174f05c892744d3a20b2eb618c7aa41966683105fe85ff4bf020bf3048c8ac92d0630cb3072d8356c16b60a0b058585c2c3eb616bb071d8bc443e660af306c951f461cc643913ec897982d7a353d10bc987abcf6a153d1bc6883414dda20cb70b87826bc12fe08ff0bef82e4493a269d10f7f567463e3a4260b4e8c2274660549d1845387a9c3cf60afb0b3d8339c2e8e5450b768c32cc147a0bd52da8820041a02088121688fc0c14160c8b046598b4618222882a168c396c1ab60a0b058585d2c2d160acb06a4830441c5178d1840087ff4dca20bd5051e9ed443db209d90ba797d461cc608850b95822acaea30a0b05858356c58f57b51865996d4682a26b519d118396a96a308010ffe905443db209d90ba7828f417aa0e63163d88f6c110965518672965428aa30a0b3ca8c7e6cc9215951844e82b342fa20d6d1f108e6f4114d4151865982f54643a6c90b728c7ff4196608830fc98214c11de0a3d05ea85ccc197616bb04dd8282c1616088b06058356c3d96347d1441551461802080305728a1b4b0a30c4506fc827e44b05705186dd85eec14160b0b06b5839ac40456f918fb2836929f230cb30bd9836ec2f760a0b0585820ec19b63d6d193b82e4c4fb63ddaa1c8cef8c5ab97d919a3e8302c1a161f0b050582c2c11161eeb072d820ec179617bb0b6d8f5b4b92161919dee85fb283230b1b06d65fa461352088706c3831643fd1769184d48221c124e1fe9057a83552b5232a73041d5aa461c8e09470f3d835ec2f8e0a2706f29a582b9233a5f06c95b246147a2f112fc05d2461232333d1f8159246196609f304be5e2463d520cb33e08824a2912316b704ea8fe6aa12308010714824a43e426580af88c3644de232183054753c4695c20e633d8855c461a3a0a70b388c7aa415fa2082bd88dfb8496220a63047f52c46a6220a63041b54c46edc21ea90531824fc137e177f05fb828f45e220bd50fad8236c19b616db05058242c1616088b046587bac13360e5b042d82f2c3e160929071491604a4220da90b4c9c846177a09fca908c7aa4196632a13e08c286418325ae104fe5304676661f5b046d8336cab420a0b048582c2c1a9608cb0ff58246c1cb61f4b070d82f2c2f7617fd28f0820043d526de106d48286451060c29046a83524140216a1066685ab2dbc308010f5487da42d320e29061485b542e120a0106e0830b42d5951e18f54832cc5aba24bcbf70dbb8414c60d6eb770c298c43054ee184c882e3aedc30a63049755b863f7e177f1df08f9b476655ae1858682fcc12f94ae1872c825641ab27d612bb093384b9c30d4f04c8823ba99c31ea93470831bc2ede0c570fdb891f4c6c168e1a87098384132216b6a870c2644132d60e1a3b08336c16160bcb04c882e3c1c9e2c1cabb0c5d3c1322088ea3b0c2004c6c221831d9982c04190239e10fc758d861ade0e6f1d995f58618c617a304b1823fc106e092f05fb978028ac3363306005e586163a4a60acb0c26c4447569618fda85ae42e297161841e97e02a2c3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fe70f3d85dec110e0e072b3cc7fa41ba208f0a33cc30042cf60dfb05a08332415620c60a93cc30042cf60b6705a0833243db96c798600823c47c420e0706e685dec16821707066487ca290f31f1d04785c1e6147a0a4ea83cc28f42d1d60798b95822ac14160b0b20ec5bee6196641b91c2e85a1414160d39041d8c9dc1b263ddb06f98d12aa77317cd051058ee615620b40a1dcc7c7418d97db98be482a748602172ea6dcc272c1416083b06c9958e4172579b984d885dc2b3730ce524dc5a6e6147a0c8ea4dcc37443f8971b98f54836a41baa54b8a0dcc5cac11565eb9850582c2c3eb60dbb051d8afb2cd730b7d3f4851ae62d8e1ec70f3d835ec110e0a072ad854ae63ffa1ee305418d2643db55cb9848f987c4697d4cb985668b2fae97323d10603552e67fba0a9d389c82c2c11560cdb0b9d85aec2d0a0a85269c82e4c10760e3b050585c2c1b760beb369c837f43ffa0cb30bd985bcc17e60b0d06da82ccc2e860cd2b69cc23f4f2614d398ffe8350c1506327707118282c1b26385d1cd3830eae2730deb062d828ec2f760d9305c99f764ac720a0b351c558e63ffa172b231cc5a141a8627d6ad1cc5ecc19656a39b91c992441bf972398f549d24419656239840087ff43db209d905ec87cbc11020903064285cac3e5608ab05058242c16160b8b0ba58272c18561f6b06dd8366c13b60a4b06f58356c14760d9305c983754147a17dd26ec87b8cfbb30cb305da8ccf42f654dd98f54832cc3ed249d919c58bef41be60a132fd0527663d5216712b889b6046ce541d997de89f7afdb308010ffe9eb643db209d90be787cbc9ab20c84bd6cc32cc89b252d9256cc26cc1baa40d8a96cc3754dcb162d986189700285b308870543879ec2ef60d0705bd8b374195164d9857a8316289b33be106ea8ff72b1b370d90bfe9af0417f970d9872d89e2ca6b160d995299692281b31ffd12c987bac1bd60beb050582c2c2e161f5b10a5822ac1c762c7705415cd66b6623690a9acc7ff492b26d58a1acc2c1c1af60966aeacc36f484416d59bb8082a0a9ab3172b04558282c16160dbb06ad828ecd2b36e8106c9525663ffa0d5b05ad82c2c2e160b1b071d9eb02dcb30cb31fee85ff417fa317b27c89e966141609f310c85a9663ffa0cb30f818220c2f261f9304298314c1b660bb3065b8343c2e1e09af0b5f825fc2ffe0a03068185acce2d20d0537cc837545d156f9985309a2641bba1ea9051e837541666083d0bee8353c9ed20cbb055d85aec11fe0a0b048582c2c13961f9b05b58366c1ab60a3b06c987f8c15b2360b068382c1c3e0e1e7b06bd823ec134e0c6704b385a9c102e4c991b50825f41bfa09bd048c8a3cc3dfe089d0566937a299331ea906d482ef41bfa167d051687c749c3168998f54998641b525f193e748353c13aa5b88af8cc7aa41baa0b332dc4832ec2d760d4f050582c2c18161f6b06ad828ec69f60bfd06c9823fc2cfa16990ff182b645c160a2d0f8e85f7c106a30d5068387c1c3cf608fb04d38319c2d4e4e1985f6831b4159a0b6cb30cc7aa41baa6c1906a78d1f41bc217e1068582c2c17961f692e0cc2064de116c19a0f4967a43d520b33065d82aec2d760a0b048582c2c181609cb05b58356c69f61f690bfe823fc137a0919056c87bfc51e60acd044e85aa4160e1f0706bd823ec12ce16a7040b937a671fe0b5cbaf4c22ac163665e98b4282a14f3d325fb0400567a616660cbb05058302c69f60b3d047f507a610020a35041a8eecc1666175f0bef837d419762499050582c1419820c0b0fb582e041a421f94be74c34cc19760a0b06058d3ec1a7a08feb274c8ff461a944e9840082b2c115668e98494838a42d0a0a8504e0892ca81d31ea904658396c43b96f698fd89a5a29ed30a3d05998353c197616bb041a8282c161617df0fb585f6c14760d9326b4835d443e60e12a6b4ceecc12ea0e12aab4c59f418b165699b0587c1c11f616a72ce85a5a610325ef0a4b4c28f41a9d71698477929241a9e0e352e7095aa41bba626925348a94c150e177b0b738d944107a08fea534c20f411fe52699a058d942c4d36da90bee8d82c68160d070f83879ec11f6167b05a382b9418021ea905228311414721679245485d7c3daa0b33065d82aec1416090b0fb582d2c16d60c15070a837d418320b0905ca85d0479ba17deb6d4c2e3454a6088705438fd8c3cf6177b070f8391c16f616e7052283114147248a90baf826d43daa3899059955aa6a8526129345482e3454a6088705438fd8c3cf6177b070f8391c16f616e7052283114147248a90baf826d4b1531ed5124c5a2a6c1520d32a454c3004722a0802a854c36f43ed160a98f54832ec2d761ebb050582c2c2e160c0b04e58286c1ab60a3b0b8d85ff417fa0d9305c9826f42cfa1fe30571964a43ed208190f7f824f415ca7b48ac94c2264a1920ae531649b0a2a2531f1d19ee584a615b240c9044c834cc197616bb0f5d8282c1616170b050d8356c1476171b0bfe82e4c137a0ae3057294f24d85308ff0f8e834f467b95429a06482264cb920ad93ce48282c14360ae5069985aec3d760b0b0b858356c1476171b0bfe82e4c137a0ae329e4823fc6ca20d3d1a0554f26135a0dad061682d341c421eff26e4c80b4eb9329910b8e8af1acb930ae52ce45172616420b80bce4c32ec1a6559c98699832ec2d761ebb050582c2c2e160c0b050d8356c1476171b0bfe82e4c137a0ae3286498b2411fe3651069e8c69ac5930801352482ab4169a0ac1056c87bfc4132171d14c883884140e202d06bd87e9c3dd950c98400983262e420c2ca064c34cc197616bb050582c2c3f360d5b196259d2610020ac106665ed26135229910b8e8301c1c0e31c10f3d85dec110e0c670b8387fa41552373d05cc830728a930c0104d48d944167a0ce70b738279c3cf6177b057d8341c150e0cfb1529959263fd20aa90b5482d244b695a49998d83002d493470104005292617aa4448b924c200ce1125c49143692a0418895c4987238351c3cf6177b04438381c4145) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e7b04d88371c10c95ad58600826a410061713049f820f48aaa0b8f26aa82964a6aa16830b6182b0c11c60be70bf38205c3cf60d7b047d859ec110e17c70493827ec3e0e09e5132a831542e9208c9059487fa4168216d1051054d561006171306718e95417ce1f231b99535564b265e850f758b9cc69f5455586ac90a92f2ab0d053f2a97254be2a7455052c8a94cc54a0b8ebf2ac2984d8aa093f041e93b84acab0d5922b0825ec3ef60d7b047d8349c104e09e5052a8315413a61f8927305b1566ca23a5916695d156b92a5f1534ca85e14147267951b288339c13ce1e7b057d8341c19f6579505c783564147a4ca4abcac2cf4b4916795849f8df14107a0b591f0a8ca644b261eeb04f5837ac17d60a0b048582c2c2e161f5b059d85aec1c76339106c95a65610061713072387d1c3cf616fb0be38249c19ce32d3050b827946ca21f23062a85d8c188624e5056482e3aa52b0e1d048e82cfc9012093eae4ac29941cca0d650b8f827bc19ea0af92f8a882746f8a0b631b288358c19ce24b90f3d8a542be2b08030b898221c190e0a870f3d835ec2ef60e4705f38349c3f8e16e70bc2827946ca216c3052a87c8c2ec57515a11298394127e091d27f2859e413f20af90b8f82994dc2a0b8f06ac830f485496e1595298df1416b27815290a87e7a8c2b0c01040185ee410420843141885ca2a42b083d053187b544b261eeb06f58282c161653c50b5d87d4c1165781586009a284b58a0e470f3d859ec1682083d215282e3c151275e4a7f2c31141c8e0b470f3d823ec2cf61f07104e8df1416b20d652af2820f4854a0b8f056487a242e5175e5856485ca2abcb1f9f2e7282e3cb4920ddd0f6a8298c4b261eeb04f5837ac17d617eb05058242c1616170b04458302c1b3616bb072585d6cd49208b30bfe859c411a66d80ae72c30f417c216d512c987bac1bd60beb050582c2c2e160c0b05658392cf09160e5a69282e3c1ab2209d2a92942941c8e094706a3879ec1af6177b0b3d8361c1b8e17c704938339c112e09fb0f638289c1bce0917070387c9cc54a0a650732838342e3e09ef067a82be4ae420a3d29d287ed42d72178d2a329199610060ab30b898210caf4a0c01040187b441ba247a505a09da4419620aa31f4c55196180209a90559827342da60dc3064a82dcc2f120b8906b982d043fd21ff3065885b2418b157a5871282dcc17c547a58600826a43da20dd105a085b243fd153a584008300413ca32d3062a8274c3f1271a50f99832ec13760a0b04458302c3d9656a4b8d2c200418022f110fad85b6c1416088b046587c2cad4b0e29051487fc411820b81071082d043d721ed1153658a96147a42a5a6529f29617aa2f1111b68964a994b1ffd05ea8964c49ca0deb05f582c2c2e1616bb071d8c222a14b0a45174983114b58a0a390b8f859e413f20df90fcf8299462b216d512c9827bc3dd609eb05058242ca78a0bab0b7187b129a4b2a532c92954961a3a0b3f2e249609418895925bf12829941cca171f04f78ba4c1a7a2910bf12de8942cf61e7b072383114b58a1f9f31129a092f44b6a25327482d1ad44b0c451d6e87e7cfb8a622585ac96092844b0c0104018221c150e1e7b0bbd8391c16f616e72c2882912b04b167916615a09610067dc50b3d833ec3cf60afb07238279c5d260c450b8f859e41bf20843062194f1414161eeb0f6a8964aa78b1ffd0fad8e09440617dc58ffe87b544b261eeb04f582fac1416090b0b8587d6c16d60e3b17888364c1a7a5a490f83823ec168e0a451749828e42e3e0c150609884c2b58b080305228311475ba0bb906fc89962858b7b8935248e14c171d6cc5860085ae42f0a09f905a082a247a7608550b945a3161a8a0da4a462c2e44e49170c58ffe85d9411ca171f04f78304c2dc60a82a7a2c24f4e88a4744aba2c7aa4183217b4a3a2df9149a420a0b0fad836ecfa8a718505ea838f4bc417d458ffe832ccb1b20c3b051d838ec12160b0b0b8582cec163616bb05ad836b417fa5b85163d5f916bab2798538c282d548b820cd50f6a82f54169e084f0bc78365c1b1e098f05478323c129e0c4f05279bc44c70974459df08396c12b60d5b05ad8282c12160b0b0b8587d6c167616bb071d8364c153a7784a7c2c2f543e657785871e85dfc92b23390a3c2c2f5411657b85869e97882b70b1ed50bd985bcc1a660b43066958e1615ca70891b289c922bb0b0e5b05ad8282c2e160e3b06c99b884172579858ffe9660417fa402117de5c61619665f8111be905c45b757e85a8b087aa2bd0b1ea906599fb648d0a17690be792b628d0b6239226c9c6e41baa6b04a542c372416817285868382c1c3cf60d7b0be38289c7d256c85857182892990b0d7b04bd5d2165746311d13d159216b2c274b90fd25e21650fa0cb2ac42c2b34697d688586008200c149a0e4d3f8285fba810b0b8917365fc169a0a17beaf82c5c74fbf2299118e08381c55e6177b0bcf85c1cb4916b058f548ff74df724db90fb493e443cfa0dfd054e954129a0b0ce506c8957c2aa0b1ffd047e93e44574608f506c982e4cc0f24638a882c204cda016105843c82882820b0a0b17de5f8161802298104d45b816180208032afc824b41c5a7005066c88274fde20887054385a1c3cf6177b047d8301c2d8e0b7b056382d043da20dcd05b8835b46e0616c311e15c016180209a90b89985e4fbf21fe906e8823c4180e0a070f3d835ec2cf609fb05a0837341b124d010510821e43ec57df9844390de43cf61ed10603823c2abf30c01040185c4cf9f20cd9104e9fbc4110e0c87054385a1c18da096d0f3d835ec2ef608fb04e68373417ce0a6705bd82e9c3ec60b410b9182ac4c6f17cf9b0bc913e418da0aa73f7885dec1ba22a98a27cc3004135208030b89827341b9a43790ff48374411e20c070703879ec2ef6167b04d38319c154e0b4104b682ac43ec6172331bcc2db43fd9437986008221c150e1e7b0bbd8301c16f663b90fb8515e6147a0d96bcbcc26a42cf608870ff48374419126c78b0bcc26a417ce) (ReplayFast.packedGroup 6 0x1eaf0440915b43e3a0ae505c891bb41c5208cb0505828b413961f6b21768f0cce6da1fd506e751bb63d5216990f54828b485da1f6906e59b3b4891942ed840c9fbc47d3a0b2eb676c32cc1b9626f3048585bcc17e608eb05ca563b61cb60a0b04e587daca4da1f9705db87f3c145e08af0f57915b41a0a0b910f8e828b4e6da1fd53178975b2e6db0e3d3738825b4103249d12eb6cf0cc1b9d6d6d8600825b41ada0b2d14e9595b63eea0b0ca2b6c20043ffa1ed904ec85d3c12ca1f04a8b6c5cac11560cab050582c2c2e1609cb31665d9b619ce16e70f3d85dec180e0a873536c827476a94a6d8497949b2e4db20913726549b63ffa0cb328368396c14161f5b06dd8bc44955a169304598390cb0db0a8306e985eca90db72ad34d695682a0db1ea905fe97eb41b524a2cafd6c32ccb75a7e8504658282c3eb63f030b7992ab2b75b0cb305e589bcc161616f3066d92ab2875b0cbb17999f332bb5b0cb3072d8356c14160b0b06dd85aec2f6616f30f995a6b612ca72ad1fee87d6c19b60a0b05858232c17967e84a756c33643cf6177b3e8091ab62cf60e0705a085b4411e14aad978887ccae55b09651eb697a12c55b080121968272c1b960bcb05058242c161608cb0ff58246c1cb60e1b0685824a41c52582d0bfe99cb4db9a0dad04d6837042d420b80b396c20043ffa0d0104408240c2e060c2d0b5687a741999432d840087ff419667ccd3566960b4d85a0d0104408240c2e06722d053187ccc1b5a16f337169ad44fd095e2d84b29d932dc5b08cb066582b2c1416090b05858206c1ab63dfd0666528b6820a40e8b916c2ff41cb60a0b050d8298cbf115c2d85729c922d85b1ffd28169b73417fa0dad0b498250c8f99582d840087ff4109a0c4d0b56540b63ffa6dcd06d68364c2d260e6504a191f34fd0a39a7066551f361002095b06ad9a12412160b0b040d82b2c12520dc1066657736eb9a6dcd843182e8c982175cd8ffe832cc1b5a09ad05119fb3413e60e130bed8282c11960e5b3f425fb3610021ffd05fe956844bb60e5b054185a8414161f4d12e65ab361636171b058585c2cc59b0d5b0b6598932f99b16bb04dd82c2c11160d5b0f6598932c99b0c010f8e8ed549a027d0106038373441f950cd860099c847ec620530723879ec2cf62c3b05a0832c42df2097118098c9642f8a3630b9a6c22643ed1534d85438fd8c2ef616e71b28575362d3a0aacb6a6cd3ec9c994d4d872382dec2dce365119e9515362dca0d94bca6c88ec2fa259610f5882d14fc0a386d063a966e413c60c78b726c7d94f3714e4d848e9d93612c65e84ab26c20ec14760e3b050582c2c2e1609cb056582d6cc49b7e8505fe50936f7127e84be26c258c69f675e8b626c7fc412514c4d840182b34167a1e890b548341c160e1f070f3d835ec11f6167b06738289c2d4e081719f1831b471fe08a31d2a85b0c19295b8da984830d4971b0c45245482912a71b167b304482dea871b0c0104018827419b20887054385a1cfde21e7b0bbd823ec180e16c705bd82b1c16e20ab111e182d0410f21ecd0421838b414d9668d964b82a9a8d1b347d22c05ea363d520da92e0c5aa363e3a6e04a546c200419722c73185d58a36180231533f868c352b91b1ffd0fdf8ef847cda0a82aa46c23041c29648d8f7283852891b090b2c985e2363ffa0cb305418336c161617bb361885eca811b0a190bfe5fc3615921f07047d82d1c188a0a4504fc837e48c2a0b40ad86c298c137d6b0d8ba782e44edc1730d856c944a2a61b2473040058c363d520815050c8f76cda1b1e7d0fb4534363d520cb30bb4834d4166a17350f9a82b5c3dae1f770be7820fc197e1fa90534826cc3f3e1ed5237a9c83414c60e63049f831bc17227514b906d47d48bea467505c79b7d415b2540d049f83644cbe9540d8ffe820f4876a6bf51a7d9d7a416160a3b06c99efd414161f5b05418308c14461f3304d687aec2e16171abdfac5cac123665e8b5fac7ff418161f0b05058222c10760cbb0b6d8f592dbeb091d049f8364415b265f5859e944a28beb0c6f3a8a9c7d4123a0b91049f5c7d6956a4ee0a8fac299412ca171f0637833d415f27515053093b84147a5654a37ac200c134641753c3a859e419466cf50532825942e3e0af906375b3d6ce6a4ab505c797dd418de0af90b8f943d46ca20ce71f2985b9aa1eb093f041e9485414b27db4afbac3004135208030b898341474aa16c3056182b644c6a08e305f385f9c3fce1e7b06bd85dec2cf6088706238339c13f60e0711ea82d04140a34d1129d85ac44bc20a20a0bac2474a52a093f0637825948cea0b8f06c89f1d28ceb0d59051e8964c3dd60deb393ac282c16160c0b213acd1f489d17c75856c8fa44180e0e070f3d85dec2cf60887305a5e1d63ffa69350646833d42e3e0a65339a92ad4171e51b5049f820f4fb6a52b51ca690ed415063bd90b6d825e411162a510f858d3ea876b1739194c5f6d618de37c533ca82d644b2652150f75837ac14160b0b060582c6c858a79e8a8dac32b4d56a0c6f1b288339c2dce09e70f3d85dec15f60d070543833ecaf296ab5a95a9cad2956b0d5931525cad62f925cb4a95ac2d644b265e85101d87baab96b3153379a879ec110e17c7049382794816a0955046493cd41c0e177b305ac5c1caf2940b5840187c8c1a7a37acb79ac341c61a94f35860082d0469a24878b39ac2984a66a6c55063797a141ab20d9105c754cd6127e083d22aa82e3c9dc208030b89949842cf61e7b05f38238c2d060ce2b49ac200c2e267955063782594946a0a612f4283564171e0d91293094d542cf616830f3d82f9c11c54a35840196b54195a703512c997a143dd60a0b06058aef468fa0b8f056c95f541a7a1f2313e68e2b2e06b0803052c8356416b20b8f2bea87c8cdbaa0ddd1bd655f5665a61e7b06839f754af2a0c870543835ec2ef60d270fe38f34afbab097b1b6987deadbab1ffd04018274c3e461f331d2a832ec2d760c43050582c2c3eb60a3b05418364c3fc6375506098301c2e3e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0b072d9f482d847089d3a115308ef10a0d92ba11c2b34f045542384c69908e2d4e23fd3f415e08ea486098d131f5a08e1c0e3dc106365c08e1baa7184a811c29841b2252610b3d82dec3cf6177b068387a1c150e5bc3278897a12b78709a905d7901849e2262d90ff487d24db86083d38c25b70e16aa08a90f4487b543f5d65c3852c8396412b2090d160e8272c17961fcb050582c2c1116172b041d832ec1a160cdb043d9f10c13460d9305c98afb43fc67885226182984f3060b6f05d785ebc2e3a17d13936949828987674305b785a7cf3061f6504d88d3ec16fe3b550603879ec134e0c6705b6828b44e85674384d48200c2e265643054e9b90c175e17af0b8e85f4419ca7df904d89b934180e0a070703879ec1af6177b06e38261c3fce62d90ff487bd410ca0ca304715b90e93060cff2b0087fbaac87089d21218b8f4b9725601057782b343eca5243851699a3418d94243ac4282ebaf887478305b79fe0c14c20d91293091d842cf60d9315f6879ecf10a0baf060385ebc19ca5960bfc1cbc4457da0baf0672903c41ade083d16dd51e0e7ada0d9305c98afb4f10a798305308d3ec153a558338c187fbc19fe255f1d5d5560e16fe081f067297a0af3071ffd0b42891dc7ab949839a7d8c6fae3070acd1a5f97a0c3eca0aeebf41d3a842d515e838600826a410067a7d239e9bbf491060a4d0726835342f7e0e6d044e8229c154e1e7b0bbd8221c16ce0e07104e823c43ee20bd12b9e87fa2d10735db1eb65220e90e20a370f7f82efc165e0b6f059f87fdc15fe0965268192c0c1c3a45fd066c9fbc48d794b03be818398c1baa718539869c1e2fa070a5906ac944a4149d4d0385aa836348bfa5e03160e87f2c11163fe3043d8fb0c703a7885040f993342d3d5e03a6fe8293c146a08351ff18257c13be5e853c009100c141609a92ce887c74114e7ef10f3d823a41032797917de9d214103d44038b95835ac3dd60e5b0f6d820ec19765e1d152f8cbbc2f760b0b068596ff43dc63ddb071c85de411095bfd840087ff43ea60d430599882cc110a0b810f4a95232dbfb1f493f02537f6fdfa0b0b06ad8ff8c827945fd860083874b3fb46bd3e808229c154e7ef10f3d85dec8d597efd86858336c96796efd8600826a415660cf104f8837c42fe2169705db833dc13ee0e0f0b87821dc101e096505669a744114e0ca70b53879ec1af608fb044b8259c3e0e753104ae85ef416a60d73067994df416aa0d8d0f9487adc96fa0e63051e822ca96fb0cb31d11832eaa6fb08011e498356413aa0e63051e822cc19761ebb04dd8282c2e16088b0605832ac3d96347d3474585f61a0a0ae53d3e9f1f4180208030bec87f642e5e533d0fc25e9f6180209a90728825441c6e089d34e888f0416e17c7d8600826a48e7a41bd04a0827c41be217f104208203c159a69d104538329c154e1ea70f3d835ec2ef60afb062382d9c19ce09670b8b8381c2e8e753104ae85ef4f37a080306c687f54186a3b550f6985a0c138609050fc25e6f610060a4506228270c108616a3071687b72837b0c01265e85efc3e3a46bd045382a9c9d5a7ef0a35ec300410060d6d04b683734139a0e2d04968d962857b0e3539865f2f6196645dd0bd95b2f63ea62958a65ec300413520803044e921c4d3a20e4d06a68229c154e1e7b0bbd8221c16ce0e07104e87dc4af42573d842c82e642db9473d840187e0c3e1e487104ff52cf67ada5e3cb99ecf6f415d9533d91c99a742c67b0a3d17888368c3f460bfd066d8f76c16160bcb26ee514f6187a6ddcbc9ec37749e89593d84d482acc116a0ab506f798e0410bd413d851e82f54bf015e3d9a3e97a12dc7b61012b3c538f6f47a0bbd05fe8366c1216095abd1ece8ec5f795a3d849082cc2d47b1ea90ffe832cc1b52703d05058396c10760bfd168e87a643cfa17b31eed82eec1046090b043587a92e07b1ffd065987d6c1b760c7b17de82a0c2f660bfd24d088f72cfbb0d31063851f7619660e5b05ad8282c2e160dbb071d9dd742f6543dd8600859ec1bf630b2b6eed5774db994ddd8f54879f4b33955dd9d998ae34f71145dd8f548bc441b461fa33c469b434ab4151dd840087ff41b021ed904ec82f643f2e1eaf06808220412064d5d3aae9cb7415ca4cdcb96ec2d543faa0c3506e787b3c78660db51d1953376196617b305ea832cc3f620a63049783044b1da0b910579837cc14260b95056790d741b9d4f5d8fba83292eebb0a6505098364acebb7e610b6387b1c3cf60d7b0b3d8339c128e456139b850d763e3a09b1211299c84a1394d5d84d19d57617aa1f332d1c9157619660af306c985a4c1cca1ee2b8aec92e42f09515d84019c22413625c490b8e82dc4180e1e7b06e3949741b9e0cf5057c85e1410ca16c31718549763d520cb31e1982e541b526c5d8b79825f298bb1edb041d832ec7efa1692a22ec7ff418160e0b05058242c12361edb041d8386c2d261ee306018250cef3b50c9055655e761b26083b071d8ff0c1416170b05ad82ff417aa317ab1cec20043ffa084d062682ab2db3b0bd534ce5367612f60b7b06bd85dec178e0cc7346256676ded21f68b4ced5934c55a43ad28b69fa74137e4a6cbf4ed3a742db20e2f293653a76c13a09a306c98319414ca0965364e87e5c176e1fcf0517822bc3d5e456d244e82b3ad93b526d0fc685f5c13ee0a3f043f879fc1cde089f244edb154ecda3650a84ec82743ee1609d840087ff43f626bed0fc68320c2fae09f7051f821fc3cfe0c81070182c0cbc3a0e6f05c897474145a561cae8ec7aa41cb60d5b050582c2c13960acb07149847415be0c490fb4828b49c39611d8fea92744fc3b0e3d2ce85787612ca0e6306c95387610320e3d3738558763d520cb30bfe82ff4afda092907149fa142d3209cb06e589bcc1416090b0b7982fcc3dd60d3b0fa582cac11d61f330b99835241cc6099d066987f942fca0b0d05ca8299411f157ed84658282c1c7a6e71040c8bef2d7db08010ffe963b417fa526d04ec82f643f2e0bb70fe7828bc115e) (ReplayFast.packedGroup 6 0xa5d0b548257410fa0a350f695a42e2cf64572a485c200c156617130fb18e95417ce0e5304a99382e3cf65278bb05c300410061713068385c1c3cf6177b0b3d837ec134e0c67068b8381c16820b6d066482ac418c2269d0bf687dc419460d7d38d85202e1002360322e4909cac0177cf304015002e3e3a0a2d06e68a4ec1006171304c682a3483e61e7b04d38319c16da75f10b6887c2411e20a070703835ec2ef60987055387f9c3e320c6d04de82b0c1bfa1f630b3e85c8c17d941f386008301c114e08f10fe0831b2ede7092106cc55bce1802080318e082d0419920ab111668328c4d9952f3871a949a2c5e709a705b69d7c2f9e716c3056182882d9e70c0104d485c4c2cf6088706c38269c18ce0d1705a087fa416da1f2d055882df4fa1229f2b7b9c2004837236031e6a55dce10060b7d14f985e1c2ef617fb0fb39a9cae6e70c0105a09f81412f61eb105be8bf8adae70c010b3d95c8ca2e55573853097a1480c145738600826a416820cc90f948322467fd51738600826a41006167b06fd8221c16ce0ce705a087fa410860db105be9a9ce18c216a304ee5c9ce19926dfca939c2ec418c162738f689841284e741b9071c82212b8e70c010f8e967f298e71f090b545d1ce3e3a46bcaa39c300413520ab30fbe82bdc1c7e1ebf0574829cc2ce6178f056c87c748d7a08a7065382a9c2d4e1e7b06bd85dec11f6167b04d38319c1a2e080704b38239c2e2e0e070f8382db414fa41b304c6833942d52168905a0828c415620d70a0d9c3004100617133e808ed5416820dcd14908dc8416ba1f29052e828d419ba1ed3046e85a0c16260becae59ca1b41c8e0d4705a3879ec2ef608fb04438381c3e0e2ac0a459daccc54a6340b1b058341c160e1f070f3d835ec11f6167b042382d1c2d4e7e333a995acce110e0a871fb1879ec2ef61f8707238229c16f616e73a99c2914188a0e6d2454827341b9a0a78b499c28f4de45493384d4823c4c7e23742b099c339c2e8e7e3386008200c188a7d7105225d8ce18160d0b050582c2c3dd6083b05e585eecb92172338f758b77417d562339a099f18284677a530b475f0cee8660a2f37919e94c109d7433bc1987e5cde467a5306cb5e0ce19ca67532fa99674c18866f232019580ce76aa169ea019c5e3c129e0b4f05279274c1a0a53d305309bc449e464d21050587d6c1b7674d2a9e9c200ce30a49a3066a82d54131e0d8f0b5c93424b892084306fc85e12b3a771d337919274ee0460a8eb8e9c341483a66f230bc75074e3ffa35a70bfe82ff4e2a65153041d8282c2d561f5b06dd8c5ec1c8a0a8305aa82fd4b9a66f2304a75734ea9a60a6137919d34efa8a6f10aa69dbc8c93460cd505278263c1b1e5c490b5c85e142cf20af91fe887a3abea71ffd04818223ceea735a705ea889eacea708010ffe85f24f4a61ed904ec87f3c115e090305979594c9ca60d052bb082b642fa235a7049e9298c3d12227b0f6a87b3ae2a7768128a9c2e4c1b264c010659827cc6b4e0bfca729c5d3c1baa0884ab29c2d541c6a08850ba75e94e127a4392ad29c200412421730a529c30042cf60dc705a085be410c97c538600826a413e20df10407829dc3cee0ad906729658452b61728a429c2cf419fd7053840187ed42d721e8933ae838942d8e1ec704e3879ec1af6177b0b3d82c1c128e0e270bc29b31419462b00a1c9c3004135268933189839441aa20b51071b8255cc3465193053097a14e3270991052b5464ed92608e538c29268c19aa1f57066b87ed43d1216b90fe287b1c138e0d7b0bbd82c1c128e0e27065485e1410aa0b14b649c295cfdb24a23061b82b3415b20ce5044e9e04ad1270c0104d4827c41be20bf1053b9868c96260ca90583835ec144e7b133811821daf62749a306bb87ed4c7014b13853097a1413220876b189d844c94260a1f0b7f9868c8a260a612f42826443edd4513856c833942fa249a305af87a242e3a255ab089de84cc3466e133811829badc270ad924d18217c3d1216a913c9964f2f4270a612f428264414dd4a1386008200c8fc60a4d04a685efc2fde4fe304728264415b217d10b8e9e04e11e20a0706bd87e9c2dda0aed0571826f47f860b92aff1c5aa486b20a5ca7f1c25bcfdb24a233442836fa8fc70c0104019638c2fb21fd9041c836bc2e5e0ccf32719868c13520ad9067285f44f5c6178507238251c1a8e0b470f3d835ec2ef608fb044387b1c1c0e1f0718b187f1415520b991ccb5eb8e3e9e7ed92e719288c86020d2f056a8b56c3d1209ceae71dda04b4460b93069782b8c4b7d64e3853097a1413221f4eac71d268cdf464063071a82b94b6c560e386008341c160e1e7b06bd859ec118e1ec705a082d1410621fc4adb1c2b6444326363040f8a01c2ddd636386009398c12be1e890fda85ae42d52178538c2833541a0e0b0704ef879ec1af63141057c859ec118e1ec705a28b0929cc717d1253187a24e30a0cd50bcf85c74bf465f04a531c3004135216a9068382c1c2e0e1e7b06bd85dec2cf6088704fd8261c1c0e62d904b887fa411620b410f5c94ee280c7702330d19ae8abf471eb1144d5be8e14c25e8504c882dbc15b25022a3d1c7fbc103e0ad936115ae8e180209a905d782dbc2e3a0ad906728ae04fbf231c105038381c1af6177b04c385c1cc5b25648a4d1c7b54e30971a384af91524a50161a385aa9c61283470c4b07258252c1416170b0445836ec16b6093b34ac5ea8e1c8e0b470f3d823ec2cf608870f839836285470b8b0bc58282c12160e5b041d82eecd2b164a38400831c42ce209210f985a28e2eaa1ee4a451c20ec1c760a0b0b859aa0281470a612f429bc42be4709f306c95bc8e17aa7184a791c2f74b3025322ab91c7cb4168167238bee9c08a8e4717fd1fe18396c17260d9305059b882a6471ffd05fe85ff41b7a798517de8282c12361edb041d82e4c1b261ee337408300c12860bbb05568242c1c3650c8af11c3004135208f118e08301c16821e7b0f848874ab4475e8505ee9288eda9a0c0b0685911741416)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a9047487ac416fa7e912338835c2cd77480930be51aeeb47a0800bd5dc2634b5770a4f355dc2274c7554abb84d482b64bcb608e9040c9c2ecf1761f1d325d9f8ec103d54bb8672924cac9770ce506e893ceaf177098d071a91e8cd8466a8cb85dc7aa447ba381d0fb49c8cca7b6443b259d53cee11e20e070bbd85c1c2d520aa906649788ad6770bd1125152ceecc767e3b2e9d54cee5a3a083b05058bef457455d3b8bdf83224c84616a93c9d82b94927659d0bc9dd84ec1a0a4b03249dc7c74145a400b3b05584ee16de5f2b3e3e5f8ee17a20c890fde8b56c2d52168d10d1598ee1b7e0c890b548341c160e17070f3d835ec2ef6088704c38381c16fe0bd10fde87c642d1a38a2a21dc2d54131a0a8d071a828d4106a5fdb27ed87b7cdfb60e5eafedc5f74e3096fdb84da8be4a9fb76bdb044e82f4411e20a07064487ef4b1416bdb85b78277cec96095ea9edc34bcc5b60c890b5482c1c2e0e0d7b0bbd8261c1c0e172f044e82f443f7a08f10b4687c62a3b708033dad8215c2f6e0c2f05578360c2f060d2f056c85cbc113a64db396d99544199d72dbb16d9eb2cd3a162db85aa838d4146a08350fa78273c179e67233b255936e153a0acd346d5e36e3eca3b54ac6dc5d2418a968dbb3ad82d541c6a0a35041a99cac3e9e09cf05e785f44f002624b066759d6e145a7acb06365ed6e180209a92f2d829041ca2095105a882adc186e0ad90f8e835c4180e0e070f3d85dec18ce0ce705539674410060a2d06369056e3fda0ac317185796e180209a9382d8250413e20df10bf887c3c2fee0ad90f948341c160e1f070f3d835ec11f60ce704b385a9c102e080f044e82b34d3a2095d1b288e3fae0b709a905599fc6c197a0abd0b5e87af414fe0c730fbf82b642dfe089d2f4d8200c2e260acd2ff185a24e336799b0f3d8229c2f4e0e1706b6833b4118617e2bccdc30042cf60b67189e82d02e3370ce51faa85f44140e2ce3057657a6e16aa0e35051a820d4c3461f6f05af82f7c2fba780105719892c159a3fc7050f50a6e61720c66be4dc3004fa0230fd04b65326e1a0e31e30b6e5526e6e422221187e5126e119217493f025626e60920d92b44dc30042cf60c67174e5426e2d120dcd1c7f82572fe3709a9055998bac116a0cb5055a838fc3d7e0a730b39834fc15b249eb0f8e820041802441b05548341c160e1f070f3d835ec11f6167b06738289c2d4e621b0bc085d04a7d60ae50672829bc1bde5e8520dc99d2c16420dd52139822142d12085f051c82c52c4370c01040182d04165a0c6d04b682b0c10860ca3233c5106e19920ac9066f94fac15ca0ce50fb2829bc1bde1f1f0faa906e43cf2097517768b474110a0b0d041d834e43e8a0a0b29e254fae145a0c0132f5879ec2cf60b410b4483734627616a8b2f5c5c4c3efa79eb8b938325c1016178ca4f5c2d54131a0e35051a820d414de085f066f99c8ccdd576eb8f6883734ad9566eb8b9f9e004113a0acd3125837bc2fa20a2d2b6558bae180209a9040182b64ced60a4d0726835341b7e1f1d06368229c154e7acb0f3d85dec131a088705b38381c3ee21fe9042c87d242db9676baaa595eac19fe0b7f0b8e82dfcd0d64e6b3535826a42e8209d10478835c415ca0ce506b787fbcbd0a1eb10ff48221c3cf60d0705549218415920e5f1a1d9202a9cd709a906038381c3cf6177b044385c1c56056a6b8600826a4e4e60aa9068385c1c3cf6177b0b3d8221c1c0e0b410ff48d8841162088d335c5a1ae16aa0e35051a820d41ade0e5f0f6f99c8cf002624b208091e8aaf574f2b2f9582274a55672732f5594bcc8756098d31d5c2b34a48543ab8600826a410067acb05548341c3cf6167b06fd8221c16821fe90596822c418da0c6105618328c74a95eab840182acc1ca609530f4182e0c19de6b2b071a82b94165a4e0b16e054aae100609d10f66912ac3d060b83067799cac15ca168916ad512ae100652f33f959eb2c18da0d2d1d2a85b0c575e360abf95c2634a4855f2b84ff94bcc16dd4f2b868297a14145a6d2ab395c2634ea9608f11dc987f9ad6570c01393982d042cf61e7b068382f9cea960aa8b695c3004135208032d1582d54f5965b4b044e831b415861ecd393982aa41a0e1e7b0b3d837ec110e0b410ff4822c418c20ca32485568ae180209a9040190b2c8b967273241582aa41a0e1e7b0b3d837ec110e0b410ff4822c418c20ca33d45520ae131a1f0d051a820d43e3a6fcb18be88c0adf97080304af8277cce46780131258207cfb960c6d05618e954e6e67cf90f5895dcafb9708a70553879ec2ef6167b04438381c926545cb8ba099b2c131a0a3537658257c9016081f06e687b443e3a56cab765c22743d9a09d12b65da08c11e166cbbd658373487717acb84d48229c2d4e1e7b047d8221c3e0e2b02a165c200410061e8305c1827fc113a490b0ba087b34ce960c6d268282c842d4e1ea7048f823ec15f642730f838305c3ebe754b243059d2e10020b811b8c82042b6970c01051687c74c5e61e7b06838229c155216a9063683084e4e5754b8b899422aaa97694b067f827fc90e2542334e85a52e88960b5504c6838d4146a08352b25921c416de672324415d92ec4967800ab25c35bc1cbe1edf339182dfce046780131258957c3fdd624b8ffe909cc2dc617791eed82a0cc9160b7533808336a889765690600826a416fe360b068382c1c2e0e1e7b06bd85dec2cf6088704fd8381c3fd21f492ac5906e46c06718b06b7837548b160b410710822c4dee616790f9690f72ab171fef06728d73a8b1708010ba085a2413a217cd28c55c62e15ca2990a8c5c2e0414420a3910595fa2e18020d070f83879ec11f6167b0b538d38a8d17557320515ea2e180209a90b3d8221c1b0e0b670f8b82d043fd20b7d14f98277413ea0af506195922e3ffa0cb305418f76cf4b21f5aa445c36643cfa3622a845c38d43ec5608b86008200c149a0e4d04a6835341bee0d7f04c1836fc3e3a0c6d04538329c2d4e1e7b06bd823ecebe209670b8b87c1c1912) (ReplayFast.packedGroup 6 0x83b061d828ec1c76093b05058242c1616170b044582e2c2d561f6b0fcd8362c2dd60b3b045585aec17d6094b04be82fcc2de60a2d058e82c342f2a0b3305bb820d41592451704da825dc19a61e890ba190b642d0a2a5305308a4ea8a2f0ad1072285ed4c9461f531ca69922aa22f0d93390b9e5441416098b32488216c14b6090b0b858236c1776084b3c428afb4802d7217a2a88312aa42f1ea9063494c9c1896094b05058222c3f36093b39045905e3d5248170bd494c9c40fa7fe6a40bc7aa4f7ce0ba9300bcae8cffcd401785689928affcf1ffd065982e4c1b2627a33a428282cebce51e6bdf3d7a147c76763315de52f9e10ee096f0fa78295c18ae1fb706b787ec4d64d4de78fdc82882ebcf0dbb072185ecc19660df3057989f7c74da0b32b8f3cbff4ddcd51e78f7194ae4980209db04099626addcf08010f549c8cc6c0662813a42836a412320e190586831c412420b8106609a39c10760c3b05058242c2d563f0305d587dd4128a56a0b473c364c5a3a7dd9325182eec1216178abfb3c32cc13460e63178887e8c12661f6f043b829bc12de1f4f052b8315c2ede1fb706b787d6c19b60a0b058587bac13360e5b0f6d820ec179617bb0bd99799c177a0819051697c44dce15e678f54832cc1bfa0bf30f3e827cc161a1f6904c982ed43dc54a67854e9769c13460e6317888298c3ede08770537825bc3e9e0a57062b85dbc3f6e0cdb06b782c2c179617bb3e5e82dbc16aa0bd5066a87b54151e5d21043787ebc159279610f4485a9c85b208fb152987c1c11515da7b2539329c101a0bd506ea87b5418ae1fb705479e94c46fa17fd05fe9348414167ea78fad836ec57da0c3b051d8242c16160bab059d85aecd54f1ea90ffe832cc2f664e3d0b79838641a664efb06695329e3ffa6f8130b8832cac94f1ffd1df085dbc1cb6095b06ad82d6c1baa0a0b048582c2c2e161f5b059d85aec1c7608b32393c2e4c1b260e4319c85ac9ebe227c7aa593c2e4ce18a0d92a993c20043d5208510628831c2ba4f1ea9065985cd43e6a1f7738935949e3dd617eb05058222c2eb62c7aa493c97c4139571278fd4829a41366751506375f89e1baa7db0af13c399412ca0baea713c34f4b3a17627b8c283774b0f5662784018328c3e460d54ad13c300413523651067385b9c13ce1e7b0bbd82bec180e0a87067d87dc411e20ab10f5888892b04f0c011bec8200a904f0b3d321185aa48d7a215106835ff1e989a0b6eafe3c20043ffa0dd5058687bac13d60deb05f58282c12160b0b0b858302c3f561f5b05d5822ac1c7669c705418304c1af20a8518398a5b43d4969c7869c85b8c110a1e93069287b12838f1ffd060987c942e4a0a83069c87b14506a0884a363c5ecc15060a130b7187a4a958f1ea90659825d43cf26a4727a38282c18161fab053587dac1b764b870b7294e1c11560b0b06f582c34176a1f690bd98326414261ea4a7a3c5cac3dd6083b2d23822128e8f091d20c39b53447767632a5a3c5e2c14565a5306cc58d1e3f0e16c73ca65f51e9b3a1fa50489838129a8f0d751e295d51e2d326506aaa3c2e041c120928a2a3cf30c181579478400832cc150a168507148232c14160c0b0615836ec2f6608f505868366464a63f72a323c5c745ea97a47b9239221ab48f484705865a91e3cf27f86a523c229cf2c1724784d485b1c8d721e7b0f588874ab88f1f6530239311e61723b54ba23c5cac19560a0b0b858302c139616cb23465211e1a720cc5170e87a4ac08f09a9044388212ff0f09cb06e582f2c1416090b058585cac11d60d0b073585b94a70d4b87853587dac8a995387840082a1460e60d951a7d83484ce954d878f75827ac1bd60a0b048582c2c181616ab053582eac16d608ab35435061e123a64872d1157a1e13520ab304438225cf8021fe8b343c26a4110e09272c6d87fa2d50f0801071c822144166168505c0823043e8263fb0b6287b943cf20944b243c24746c066d4cbc43c29841b224e4d06975221e2fa21fc4b843c26c4df215087840487da2c10f09a90be896584180e3f590f3d823a46c61570784ba879e471d947078572972caf60f0aa91af985aa2d60f3d6d04ea921b42db6338d1a3e50c1e85361fecbe83c324cdb395d07847f82474d4b14d07b72682a7aea0f6ecb3e4d5541e83764206b283d481ce4ea6106bc83c26a43ee20c070f3d8221c47fe7e90b083c2e6c1ab67210bf03c20041a9608cb0f75832ec1c520a290586823042e121fe51eed87e8c1165520784cd8396ce42142078ff482f443f7a0d710f8c82ac41b120b40b203c38f4d00d440785058266c1cb63f06b403c398cc2fa0e6eb803c34f4a00f628d3003d22cc6c160b2d06968341c3e0e38d30f3d823ec188e0b47048283112d7f70cad2d8652fee1b7a2fbcb9fdc2d646a4553fb844e8cf72c7f70e39040a50fee1352171d14c8939ac11d20bd1279d557ee8df63c970b6b823dc3f9e0a3f160e82f2c703a0b0b04d18336cb9f63b33069f53bee2dc6174305e255bee3ffa0b43066651beeb5f60a3f14e756beee5f61fcf1e4b52beeb7e20c00b97ddc3ec134674fb2e7d8298c1a7d5cfb86009a744113a549aba7dcd82c90e217070bbd8381c1cc60a6338c5835bae1f70ab31b0188f74def64f7b04b98f25adef716d71e4b53dee13520ab30b8e985ec156a08f7323d9b534a6f60a6eb9bdc25d478a5537bb8b087b5419aa085f066f87a24159216a935609a282caf70c0104d482f4413a21fe905a082bd411620c58b0bdcae0452b6360abf3ddb9ec18015e7b8b8e8ad52dcf77e3305a3823ec3e0e527ab33dc300419ce09e70f3d82bec1a0e0cfb293dc5aa41552427b8b4489ccaf8f709a90656991ecb0f616e93dad8253ac8f709a905749ed6c2f1d587ba55d82d3cbf76209d0443879ec114e73f1052757eeef57657bb0b4783394b57557bbb9198293c113a6dbb2fed99c8c3daa0cd505478263c1b1e4809057292312db7766bb054783754b5761f650f478b47410760a0b299d82ed4161a1f751f81506ee1802))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3150ae37c30042d721fb535e7833d415f2178507238251c3cf60d7b0b3d8249c144e0d55064a85e2495096faf840182accad5e0d53055b8247c173e0b9132d787d7c186a16b90fda85c54184e0a270f3d835ec110e0a073536596be3ffa1f53054185f4c3fbe1fd5067a82be414aa0927069397abe3cf60d7b06038321cd4d956af860087ff410060cb33097829341a9a1fd7061f85fbc193e37832b978297c3ea60a8306e985f4c2f6616df06dd87f5419ea0af9071e8282c65a60e5b0f3d85ff41cce09bd062e55cbe186a16b90fda9b4bc76aa209d044382a1c3cf6177b07238309c3f8e492eb697c301c140e0e070f3d835ec2ef617c705138351c925f17150bc282be41bc9612fa0279693c929e0b913847980bcf85e0aef071e87c74b8e6365106738279c3cf60afb0603833eca9757c2f8ffe910bc2dde1f53054185f4c921e1eeea217ced54ce422e8105b18358c130a24b8a817d3434829d602f85f29e73c15ae09ef0b8f85ae43f6a420f17409af3cee9e0b632e935af3e18020803354885e1440a60ca30b7c8d94452020ce705a0879ec2f120c2715805e73e3ffa754f05418310c1c8652cf3d67833d4ed9e70cf06dc9311c748176cf8b5c87ed4841e2e813ba75eb3e13520aef0b5c8ba043e3a6e3ca967c200cb19e0aef0b5c87ed4d5222e810bc28a1b4194629010f8e924cab19f50cf0f7785ae4e19f2e811daa5433e19660bd32067c5ecc1b760a0b2c475bd3e1c7a530924385dd3e19ea0af90bc28391c128e0d470f3d835ec2ef6167b06e38339c3d8e09170f93919942f19754f8ffe8300c1ba6454f86598334c2f66278b069d5253e186a1fd5372782e44ac9d414f8ffe87e7cd97a08deb727c7ff41a3e6cbd058f5593e1c7a3b552e399e93e42a20c06ad27c300413520e5104a88354412ae0b5705c8825c4180e0a070f3d835ec1b8e0ce70f638d94468261f0d0546836943d0a1fc4a027c300413521ffd0659832343d1a0d8d36478394412a20d510f6b8255c16ae0b912b479063c17ca1f5305418374c2fa617b3066b836ec15f20a0b1969820ec3cf616930b639b212831f5c610fab8d9442d720ce71bed87f12ad1f1ffd0ff18308c3f4a0a8305e387d4c1af65c6105738d942851f09ef05c89723ea69a209cb647c2e44e11e209cba47c5ecc15e616f30b498c9b417f9588f872d820ec911f32230b495c23e110e0a8729a6879ec2ef64d4d05775bc3e2e7a0b370707832bc117e0c7f05ff8307c2ede3be105c88356c161616bb0f99822ccaa1e534d104e9a43aaa1f1ffd061a87f541abe6cbd06ef5a43e841e0afea487c33d415f24c4719695843e1a7a17912e079ea8c5d256e0f850585d4c7275760f8fad85b6c1416088b0f859efd2b41f0801066087d042d89720f914182002a41f0d3d29798c14a841f53092b905f03e2d721784ae07d4bcc6ca22f7915295d03e3ffa0cb3072d8356c14160b0b0fad836ec18f616bb045985d4cbb5a4e76affbc30b415596ff79b288ba4a9fef1ffd26fb838341b260b932ec291c8cdc425323050585b8c12360cbb3d808308c144644f6a6fbd63dc17fa55a1072d8256c1ab60a0b048582c2c1b7609db0b5d91dda83ef0cb30bd985bcc13e60d93070687cccbb5a0cbb0bfe8282c97f56af78659976b42f6617fd163d82eec1416090b048d832ec1c3608b306169753289ef0aad0b4e834cab1ef48f72ed685ff291ef1ffd0659836f45f7a0a0b048d832ec11661f330ba985a742de65676a3bbc32cc955a08b30ba9915742f65737786008200c3f1a0a4d0726825341a9a0bd70f7b828bc1afe54773fdb8319414ca0e6504b28327c2fde096f071a82b64127a4676a73bc2a0ca20a17b2ab3bcf76c12460aaca33bc5efc2fa20ab32f3d85c74ee6e0c070503939ac1a261e7b06bd8225c3f4e6f36aa3bc3874123a17bf06df834f415b254b7063682634fde20bd12b655fede127a6db7052c82434583a09cb05e587f2c14160b0b04459822c10760cdb043d8298c107a2bed16dd5b6debd6e09a307318298c12de0dbf071a839b4114e16a70f3d823ec110e1f07152991cdabd6f17bf3b5b82b64b56d76b785aa838d4c3465fdb041e908dab56f72b7041e952dc1b7d72b7a65390e4c19aa23dd0b6f82ff41592167d264d82aa2a96f09a9151f82c74194e16a73d65835ec11f61fa70f8385aa46906171905765bcde1ae60c7d05765dcde1362171d21839191a8e6f3de104d45ecde1802080305a087cb415620cc921ee8c04c19466cf2ae9bc2984172248910fdb5d4de15ca0ad929799401a8a6f09a90f4b833a48d1651daa49bc2b6419ca513784d4828b43e3a5c732afc9dbac11d21f490f5895bcc3e1a7906bd1bc313c1b2e16b70f5b8323c109e468b3e3d508de3d524be706ea9965cffae64370bd49805ac86f1ea9241b9d21417526156b41bc2364e1754837b82b91a2cbcae51db040c9805affaf0cb3266b82e4c1b2609f3356b9875ce0ae468b2f2b9476c10321ffd065985ecca3ce2fbd05dd8300c1c860d4305058242c2e560cbb0fed822ecfc4e39a30f3c8384ac3af1ffd065985b8c2f66648b06dd8308c1c460a0b2139834ec19763c1ab56bc20043d520e010b80831a4f2a20a0b0645820449f214cd78400820ec14760e3b050582c2c2e161f9b0b45822ac17d669570fc885a5c2f2e16d705eb834dc1c02170104cb828dc106e0811056c82b341b222cbf054285a141cae0e39069c85d5c46d60a3506bc957ec3eca0d56b4abc7aa4f4ae086906d48bef2c2af468b040c9476cbcaf0c4f06cb87adc2f1e094f06478213cec4d7a578659825f417e60b0d0f5a99e5ce0ae2fbd234582064a3b60a4f0b478313c1b2e1eb70bc78253c159a0ce525f85c15e19e21e9706db823dc3dee0a0f0ffb82fdc2d6e4cb9063b59e5e176a09b517de825dc19e21e9706db87bdc161e1ff705fb85adc146a0ad90f8e8364498996597840087aa43ffa0cb3320b9485cf7ce0cf10b7887bc43d2e0db7047b87bdc141e090105d4821a43fee0bf70b5b82b34a22e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9b04ed8356c147617fd05fe82dfcb892ea010b728397c186a16b90bc2859e415f20b950f6f79607b2028f0173408282c18160a6b050d87d6c1b769e8164c0c7ccc157616bb0f5d8242c1616170b04ed8356c1476171b05feb7a0779023f02cf40e220416160c1b058d85aec1166a501778085b95a901e68186598396c10760d3b065d82ff43e6608b30b7985ecc2f760b0b066da8a05a5031f5319c8930042d25a2818ffeb0a06ea9e0cd307219223b79031ffd06599c37c13e60c030b49a320612860aad2864836b3a90308010ffeac20511020b0b058d85aec1166754f054182d0c155a60c906d6622061ab6f081be1f82ff361031ea97780822cc157616bb048582c2c16d6330b06ad902341429ef018ffe832cc3ea6586cc780c5cf43d3e3be1072d8256c1ab60a0b048582c2c1816081b058d85aec3e6608b305a9a94041c9e0ad976808377c15f232590b5c826e449720d5f05e187d4cb919ed01854a85f4cb91a1f53049e8357c6c161fb50f449ca134a0308013dc4824a41b5a0dc12b7d7640610020e35061a87f5544020a0b06058272c1b76ae013dc4824a41c529e0106ef8357c149253fecf00dab34bb9a6d9cd700c393c5d06098f690082aec2d76090b058582dac1b3609db06ad828ec2ffa0bfd7500c7ff4196617b3386f8300c3ea662dee900c32cc3e660bd30bd96880619660e5b065d8ef8417fa1f33045985bcc2f6617bb043d82c2c11160d0b0fe5909345d06098f0be987d4c7bb5b8018f54832cc2ed217350f9a82b5c3eee1f3f055f87ea414d209b3049f85c7ccbfe0e35061a87f54171e1f9f046f98ffc880e0801060587dacf712767f2aa354ffe1c120b80b1ffc232c3d960a0b044587d6c13761f3320a7822cacbff37c50f4682b64413a0b8f044382a1c3cf6177b07238309c3f8e637f054a83794e5fe0ccb05659ebfe12160b0b06cd8356c7e0d72ff84009ddfc14160e2b06b58246c19761f33045982d4cd2c21f9f281787d4c11b616db25468242c11160815047587c2c1c12767f05c05ddfe10020c0b0fb590b14ecfe092905c087fc41c1263810fcf58dfe11be0af93e0793432baff1ea90659832b4f4fe1f5b066d8282c1616099b072d832ec2f763be10bfe82ff43e6616f30bd9939fe3f520bbcbb3fc200414920e29059083652f4ff6f0f332f832ec157616bb04dd8282c12160b0b04458302c1a561f6b0fcd836ec12560b6b06cd8276c1ab60a3b0f6585ff417fa09bd0b3e9aefcbb7e08570bdb830bc155e0ccf3cdf85cbad77f0a612f88836447f360b9106378315c87595dbfb4df8295c3ede0877053782ebc16de79bf851682b34a17d69bfbbef9b0fc9d7d71bf8596834b42f5a315910298890c2d622312a75fc3004100652bf0526839343fae0df7053f85fbca17e17bea95fd52fc14ee0957050f8247c103e1f1d071e99aeaa97f0ab3305f879cc156e1f0f04ff987c4145a50bf871e957c2c17f4b3f2d27918fcf67e6f3f84d482acc3d7a16ff0f8e82b34e3357b3f871e906f43e3a5a26a59fc7d6419b2433f05ab9a77a867f0c0104d4918fc927e095105a8838dc1c7a1f1d051682b34c3222a3ea49fc26a41566534d2e478ea8c55461ebd044e82b3415da09b119e382dc28c7f0c0104d4837c42fe2080f071e828b4159a5d81151f5f0fe19665c3f8b7985ecad87f09a904eb82bdc1c7e1ebf0f7487c7c1bde534d155185cfc113a0acd0516826c41c7a0b7111e08a8faefbf0d8d071a830d43faa6bdf3f2f837bad7bf495f06008200cf6be75df0526825342fde17bf044e9c66aebbf41df2d2791b7c14ee0a1f28ef8207ad3bf1e7704cf85a7ca3bf0e3d29849f1f283bf0ab30f3982adc3e1e09ff30f8822741c7a5242a36fc7ff4b49e60df246f8300cc5be0b5f2a6f58b7e3d521ffd05de8c88c1432169306a183452a9bf0d7704af87c7490120acd071e9340291bf3f03386fc32cc13e63150b06fc7ff4196617b304f98edf42d254f5f840087aa415e216f1051485adaf6bf08010f5487ff419661735056b87ddc3f3e08df05c782e542f2a0a4905c0823e41c120c03040a9a57e58e60928a4afc7aa4196616f32d1c829a412f97e5f8b9f82b34113a17d10516838f4ad95665f84d487ff415661f3304598274c16a64b9f065a82ad4185e0e3f0f5f829bc3e3e0def05c89c17c186a1fd5042f9b2f419bd705f8ffe90c7c10be1f53054185f4c19be0af9052a8249c1a4e1e7b06bd8391c15ce6ff6a5cfc30041006669f0bec87f64107208570bdb82abc199e1f4f0b6782e44bd3e599f8bc29a67e1c8e09470f3d835ecc08e1ec7063a966e2bd3f1ffd061a87f54139e6cbd05e759a7e180209a90ffe9e47c128209f106f882fc42fe20cf70f87821dc14ee1e7714c19a27c186a1fd506bb9b2f42eed689f8ffe832cc863e0d770fa982a0c1ba617d30bd985ddc1b760cf5071e8282c1caa0e5b049385ff43cf609bd073383972863f69610b5c8309c144e1e7b06bd8339c128e365114365e47e3d520cb332b7831bc18ae1fb704b7833bc14ae1f6f05d785ebcb83e0a612f889b67415e617b306dd821ec1416088b04658396c81d27580ae0fc7ff410064f6f0437833d4bede40ef0fd79d53c15060c4322f787c7413625bef104e8ed54180e1e7b06e38339c10861ff9048982192b7df0803064382a1c2d0e0d7b0bbd823ec14ce16e705d38210c16da0e2d048987fb28bdf0c010566822742fa266ef104e8221c150e1e7b0bbd87bec180e0b7b05b8832c489dd66ef86008200c7eaa7dcb06038281c3cf60d7b0b3d8371c124e0ce704fd8210c3ff20d552c77913be1682178926f3563be18020803065887e8410ca17230536503be3ffa7a6f065957dbeb6de17d50fd753dbe3ffa0cb305e985f4c15060e43206756dbe3ffa0cb30fa982a0c1ba60c230be985ecc10de0dbb041a8282c98ba0a8eb2b7c7ff4df5e17370f9f829fc3ffe0a1f04cf82e44ecde0c350fea82d7cd97a0bdebb37c7ff419665c6f05af9e9be3ea60a8306e98308c2f660dbb050587b6c1076) (ReplayFast.packedGroup 6 0xa6904d996a441726094306d68a9cc1235d61184d482985782217e9049a8275c15ee0c2f071f822fc3d7e69330bc7a2d8447ba360332439a92414de0ae53f1082b649ef6173ede08f80442dc60b93041d830ec14760e3b05058242c1616170b06058286c1b160bab058d82d6cd49217fd0f5487ff4a1920aad7808c7d0c3e9a0bc5070c83343c0230c010401bbf84149a0df7061f831fcd266af60f7f0e8f8410760e3b050585c2c18160b5b36a68ef8516c21ed7067b820bc3e7e1ea9065985cd43e6a0abf0fd4829a4136609ef0637823948589a3e18ffe82e4c15c609434af0a378516c2173d0707832bdabc18de1867b820bc3e7ed5e186eaa97832bc31ed7059ba2d834bc31ea90659bfb8516c217350f9a82afc3f520a6904d9831bc15ca42c506058382c1416090b048d8386cef39fee185ff8ef84183e0aff0bb78396c11ca0a0b06059ee241c9e17d1056c9c14c3daa0d5ec370c7ff42dc60b931224828ec3e860b0b20c872b86180208030bec87f64107208570bdb82abc199e16cf04c89667b79c30c01040185f643fb2083905578333c2e5e16cf04d89821b29c30ab3053f835fc2f7e0c9f43b0979ec1a263edf06037a3861c8e0b470f3d823ec110e1f07239b743863fae0a7f40e0825bb41c33f113f3d7038658767b36c070c200417020ccd041682ab33ec30c89224d7bd8647ba35a6d7b0c300410060e4d04a6835343fae0a7f3fdb8213b4ec30ae50fb285ebb0ec30c01040183934129a17bf0bf78327c16ca7736c5b0d3564d266c160d9b0da4ccf8664232c9b0c7ff41966091b058d8282c16161f5b06dd828ecae020a82d6b0c396c12b60b5b05058242c2e161f5b040d838ed49820d92c2b0c7f841b59f961a8f38afb41b760a0b0ff58246d4981c961865987d6c19b60a0b05858266c1cb617bb179370586f4a6423304278323c3d6e7432cf30c20043d521ffd054eb3485df420d6905b4838042e0217a9463087ccc19760abb0b5d87aec1416090b058585c2c3eb617db06dd8206c1b360d5b051d85c6c1b26788552608300c1c260bbd105d87bf318c31ffd0659ac18410760c3b051d8282c12160b0b050d87d6c1b760b3b058d85aec1166ef015cd085ecb60c31ffd065982e4c1b260af30611832cc2f663ddb06dd85b8c78f5efa18ffeab2843e6608b36550a1e84994e25930f75827ad05420beac3d0c20043d521ffd0659829641cb2095906ac82d643fea0a0d74d0839a43e029da105c98364c1c860af306118f76b3b431ffd041d830ec14760a0b048582c2c14361f5b06dd82cec1636ef012d1cae6861ba60cd305a197fdbd3431ea90659a6a84126a17350f9a87b5c19ee082f061f87cfc157e09b305c7b6a8418ded6a1041d828ec14160b0b06059f133ad431ffd05c98364c1c860c2305419afd469f6760eed50c2b9526419aa1960e8272c703a3c7ae550c7aa43ffa0cb30f9e822f43dfa0e5b04ad82d6d05430a0b048585c2c3eb60b3b071d91c9b59431ea90659832ec157616bb0f5d8282c12160b0b0b858302c13960a1b0fad8206c1bd60d5b051d832ac2e360b9306c9bb48414b20e5904ac8356416b21ff50506b3c843e7a08bd0f7e73c863d520cb36190824d42e6a1f350f6b87ddc19ee082f061f87cfc157e09b305c7b4c8418de4ee1071a92c9c6f89d3219a7d997a326430d052770838d46f89c321840087ff4583a090152608300d1901ed2192c98ef84994dcd218632829941cca096506b2834342fea0c0d0706975fd0d82d6215310833c42d2e0cf7070785fdc10eee6816be08282c3e660c0b04e585aec13760b0b04458356c3d960bfd2126b64043d6e09913e29758863dae0b376d60830db4c43e7c15110824dc181e0caf063f8307c2ede3be10bbfa2b041cb6099105058393c1816b820d110c7aa41966d7c1056b87ddc105e0c3f0534826cc127e0c6f04f7ae0049dc20a6168108282c18161f9b1962ae08612b60d5b048582c2c10360acb058d85aed4a0208b2e810c7ff411961feb048d832ec135a0dad04598248c168629ed52806bf061416088b04658396c3f96624cebe0f63044f16e680f3e0c300410061f33065d82aec2d761ebb04dd8282c12160b0b0b858222c181609cb050d836ec1b3609db06ad828ec2e361ecb1df085ff417fa89c17f6085f643fb208390bcb836dc105e0aaf06978333c2d9e424d0b978323c13620ad930436270617ae1ef7061f829fc1b7e096f21268213d0383099139bb7fb063d524e7f6360b9b04106e1f7f05fb82a7c3fdefb81053090eb44305e6c18659af2042f65c6c1ef40835bb0d830935045f834fdb583e68105058286c1b76d8c164c062b077002ccc16ba08232c15961ecb050582c2c11160dbb06ad826ec77c21f335860822cb99831ea905b485ea571821f33055d9ebfc2d75a4c18ffe82a0c199a0a2305566e3076e82d8c1d860b1e041165e8c1840185c4c4dc608431e2a85d8b6183f081072d8256c16b60a0b048585c2c3eb60b3b071dbbc043ffa0cb30bd98334c15e63950dba0d101c1b75d741840087aa43ffa9641057885bc43de209690507824043e020bf70b3b93d7c14520e35056ca8505e28208b34aa0836ec2f760a0b05858322c12360cdb0ff0826b41b5a092305a182a0b2a830cb37ca08282c1cb65c3f05fe7e5063ed61f5b7780825dc2d7232590b3c82be448a5f141865d85aec14160b0b06dda220342831f33065d82aec1416090b0fb582dac2f2a0b77057c8c964147216b9040a825db2c830ab37620879cc17fe0cff6c80b9a0414160c0b04e5829ac14361f5b06dda7a043e6616bb05858356c17fa424d05a7827fc15b2093d1e4b7b1063ffa0cb372c085dfc3efe0a9f7dc0a410550820a0b0fad836ed8f0208b33aa782a0c1c86748ed420c7ff41cb6083b069d832ed850208b2c820c32cd6f020dbb0bdd8282c16160e5b041d834ec19760cdb05fe822cc2de6d280dbc0c32cd8f0208b37780970fcab41c7818b5d82c2d1101fb818f99832ec157616bb05058242c16160a6b0fb5836ec16d6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e7b0bbd8391c16f6ad718b738cf4b9ae34d0929c6971254ae20c450f6685b346229a57186008200c9a12538d2e248291512e20a6d0716824b44b05897185539fbc42ef60cd907039acebc2e308a70f53879ec15f6167b067385d1c97199e71866d85aec5e224784e738c20043d520cdb0b6d82c2c11160bcb0f85b69c38ce308010f548302c1396da71a84382e0334e342252d62882741c8e0d470f3d85dec2cf60e07257d789c617228c30d138c7b5419aa179ec138faf45906208010f54abec415e216f10ffbb01c550e2a47162389bc8d3c6216b6d238ee1c588e30a3d0b5bbb8c4c4c1b871d31885add30e30bd50fd1a81c350e31ffd06ee82cf42d6e0bd51e999329c1486a07186d191a8380e30a6115c982f54147a0929265388c941195afb1e2989a4cdc7618fb1a8038300410060b8d15298221c190e0a8721129accc3cf60d7b0bbd8391c148e0b7b0b738cf4c188a08610f5182413c7638db144d882e45db62793d39078322cbd72168af6d8de8dce0b60819341b636c716c20ddd42d885e45dc628ad1047298984103d85b1852785a3c11cac9b11669859ec3cf64a46e4d8fe0c5086189b1b1409c8cc703a3603053082a741c7a0801060087aa413528cb10527a10c4114e0ca70f53879ec1af60afb0b3d837ec110e0ce704fd85d1c67a61e8f168e820ec1876093b05058242c11160b8b0fad82eac129697310f6a83354131e0d8f5ee885d4411a21f5172e8632c610021ea96d988b47410760c3b049d8282c1216088b05c5830ac3eb60bab04a5a5cc417ea1ed5066aaf4c4c846360b0683879ec2cf60dfb36b6b5cc57ba208d10fa8821c43ed20b8106909222bae630b1d04ef65cc78c62533af398c229c3d4e1e7b057d859ec19cea530ed98e8cc454a608870543879ec2ef60e47045382dec2dce33d3541868cc6c846a8310bb29843cc00dbd3185c68a94c11b208870543879ec2ef60e47045382dec2dce4b8d38d1694c62e8e33d2e298f88c42f92179145186e4c63d520cb306d48234542620a0b062587bacc9463c530bc582dd44fc5a13185c58fc0cc9460b7507258c21478a59e31a940bb8c6114e27bf3211738c61a0e1f070f3d823ec2cf60ce705a38cf4b4c630ae55918718c610021ea906d482ed411a264a30586831c4164ad9d0c518c2b94f70a41bcd918c2b64a7f5d231848a9a28c1a29e231854eb08c34463209d257d708c718622cd30b3d879ec114eac317618c28f5e861ac318527838f4f2c18c31871e985f3e8630bd55a18cbc443f460da313c195684f11a7a3cc218d4a04149df831845387a9c3cf60afb0b3d984cb506352810b4f720c63d520a59072c825641ab2090d05c8b3f453fa21f6905e582c2c19b62f10cfe8c5adc15ca0d3d215e73f476fa216b705729c01b6fa31ea90fb48272c703a0a0b0572b6f445b760ddd280376f46149e420f0b477af4613463651362a8339c3cf608a754e8b0f441ab25309052770f46d2660e3d4ce87f7465bbe1ea8dee8c300448060c710ba0838c416820b2d06e4827e418c1d5d1850587d6c4805e5d18fb482e0411320e210ff48bb741681d9d1ad078a5b333a30a4f058e94fc353a317c93dc29703b13a34927160e7c74619124548d8e8c7aa419660935069a82cd42e6a1f350f6b85f3c105e083f065f82afc14d2f2d14c68a1b45f5a26c55255a82e3c1a7a5c0ec368f6b45f5a3093f5d68c20f5b1a1dad1857292ad4171e1791069ea2b46145a48b2f968c3874123a5295059f824fc17220a2d05729c224b892538d2dc687e7c3daaf8d12a9282914188a0a59056c828e42cf20b8f3e528b853f1a30d8d071e9d41bb1a30a634068663461c6ae8d1a55a82e3b51a31eeb06f58282de1a30b0b0fad85aec955990d18f548315c3f6e1f68e068c37ddfd2180d1840087aa53cc20b5507068243417ea080d7b2887e4414a20d6905b485a5c2f2e16d705eb834dc116e0e010bd482a7494ce0bd5066a87b54132e08d70bab87a25faa2ce517f2885ff3faa30c4366a8828dbbaa30cb305de85ecc4f16099ae6a8c24f4159250e104019ea8c19520d070583879ec1af6088704938339c130e2a530421837e41066769106aa98b64111a0e570bc285b8c14722448ff28e79441726985106c9679461876090b06cd82ef39ca30d5b1e4cab583eca308010f54a414419e20e6904b487a5c1b6e08f70f7b8283c12020ba9452882f542d6d8a5186ea87edc13221ff74228ba144172616e3063b833543daa08e505bb825dc127a1e8905649ea8c3f6a16b9065485e1415f209f9307161147d0a20b9306c982a7530a3c9617cb07a14618760e3b048585c2c1b360b5b105585ff320a308010ffebd44537223be12e468396c12b60d5b05ad8282c12160b0b0b8587d6c10360b1b071d8364c144609ad055682b04153aa4c0cdc8c7aa41966929152c8824d42e6a1f350f6b833dc105e0c3f0f9f82afc3f520a6904d9ab645ab226d4cd6c8c31bc854a0b8f72c89a925ab230c0b37c48382bcb230ad96d50696463ffa0cb345b08d80c47ba6a4905feafa441b2609f33d808288d26c217b30556836ec14161feb27fb99d23fd23d0e104276fa463d521ffd041d830ec1476768105058242c16160b8b0b5587eac3eb60bab040d82c6c15066749407082ab416465a0f0511825143d4a1e99235d64a47d9228b610f5487ff419661fa90534826cd2922d890f648c7aa419669f110fd4829a41366b8914a48c20ec1c760a0b0b8587e6c16b632c4dc48c7ff5b1230d93704882ff41cb60d5b050582c2c3eb60b1b39c082a0bc123327305058246c13360e5b0bfe9cd6417799f119b0198a0447ba17fd05fea5c44d7825d593cc265c4610021ffd041d830ec1476768105058242c16160b8b0b5587eac3eb60bab040d82c6c150680e104d6836b414460b23041682f043d8216c504a29a8f51a230b310f527d4463d521ffd06598300dac2249591df085ff417fa81110b71a1b8417261f35061d828ece102090b05858362c17560b1b7808836b302231ea90ffe832cd16c2) (ReplayFast.packedGroup 6 0x1e7b0f7d8301c165e17cd3ba985c7416e209b10567b02a41442098506dc97c55c1531ecf39bd8373b81531ff10bc487b3c136ab728ef94f1ca43fe217890f67adca4136af729ba198233b6e530cb30586820541be63a2306b571ca70a52fb28c394c2744165dfb2985978200c2f9a77530ba28a6449a12171d06038281d18521e7b06bd85f1c124e09fb3005828841086098506dc87c8c3d9e09e504aa826d41b9e0b0d0f3a825d489420acec294c2e14165e17cd04e88288413f60d7b05038a6431253086504b882b3c168a0a0704ba835ec78a61ec70fe28233b7c53a3090bbf820dc127e0cff06df82fdc189e6933051e82f541c3a0d1d05bf82b94a71a5c495514830d43faa85c8d514c3005239217810ba085f3413a2bdc95fe4a30a4191a1f59104e8221c190e1e7b06bd87bec120eb9c8c614c26a41006171314c88301c140e0e070f3d835ec2ef608870633827ec130e09670b8b87f9cc0160a210bb1836e4114617236d24baa242ebaaa48dfe4c200c2e26f3c914c88301c140e0e070f3d835ec2ef617c70493827ec3fce600b051085d8c130a0db90f918397c13ca09557ce47cf26191a209d04438321c3cf60d7b0f7d82f9c1a4eb5c8dee4c20043fe2178944e4b0bc41cbe0d217678824a36b9317133005828842ec60db93313a17261cbef9c9f50487b7b73931f8905e4a27241442098506dc97c5313931ff10bc4828a5d9e20e5ec8e4c30041006171305a082ac5f1920c8d0f4688274110e0c870543879ec1af6177b06038309c1cce0be705fd82f1c14ce1fc705b885f443fde8cc90bb18328c1146172348a482194183a1fed0fc482a7c2eda1f6d566487fc5a1e20a28d664c7d7411ba0a5cc664c200c2d860cc30bc2827e41bca1edf0b8aba8241cbdf8c98600826a410060ab30b898a64486f20c0705038381c3cf60d7b0bbd837ec1b0e08c706338345c112e0987042387b1c3f4e1fe761a48351566921fe94a24b25242ec616c30bc285e8410c2cb490fd982c4ccb61cb498559835ccbd0e2972d9a4c200c3f7a0bd120428a0b5c491c34984d48200c2e2617d15ca485d8c1946914964a485e143f121fe90b5c87ef418ea0e5f0f8cbb3c43fe20a28dca4c200c2d8625630bc2887641689c94984d48200c114617237524a452610060ca3784468526189eba49052c8243586122c1d04e582f2c3f960a0b05858222c10760cbb066d821edc2120ddd0b7e8e075ce11ba49bdc2b9123b4931fe905ccba9263f320c1cd524c26a4156608e90fde835749b9217730f6978926100617130bb1829e419461784de24c322c2d161e8b050582c2c2e161f5b06dd828eda8931ebb7084651262df26046f224f22243fde8c891c0e9c8cc6c0621830400830043d52edb1314082dfd9612c989064682e3454a608d904438321c3cf60d7b0f7d8341c17ce0bfb51c482d0576127273071082a7c19520b8141848b4743d121f51041d830ec1cbef70905058242c3daa1f6905c582ead8c61a389840085d042d1217cd05c0832a412420ac90f6f83355d3120a9f52c485d4418e2d5d10625696261006171305109802c130a17630b9197283d3130975133994ceb931308010f54826a46c160d070583879ec1af6088706c3ac22413f6098704b385c5c2e8216890be682e041242e289754487fa411320b7d0fb4ab42411a20a9f4184831c3d5130ab30fe887ef45cda600b0f8c82d743ee61ed2f144c26a415921f490f6f87fa410321fd10fde8ca845cda4d47072f63226180209a9070e82dfc43060ae5056c8c70453220c070703879ec2ef608870b839ec1b9113174510c1a5c23e11308a306306c22610020c0105a0838843e5a0cc905c087d056e1208191950bdc24153e16f905d890f73ee13830933ee6dc261006a70936b965c2615b2e709aac58d82b4e1316833d4571c263d7208310be68fcb376130c0105a09c9cc3e5a16f9293972c262cf60b7b0f3d85dec1a0e0a8715298d82b4613091d5d6870c261ab22182c184c312c12960a0b0445836ec12764c22d684c7bd47bfdcd099fb18a94c8e6e340b50708341b2a130c0104d498b642fa23163253187fa42d124df0cc84c5c7416fde9098656a09c41c3ace08c484c2004142636a327ae822841661e1098ffe832cc955a2f11045985ecc1ba60af305418390c3d25ce09f1388d944d8aa16e70bbd82a1d1811e6098f54be8242eea86099353addc3f4130b0d046283293b4130acd071e8e8fbd4130cb3790482f4c2fa6fff0f904c32cd51a21f33065d85aec14160b0b06dd85ecc16ea0b0d06da8bef4c20e0d0977f86302615ca209d2d136d0261c8e0d470f3d85dec2cf608870703a88c3f0130c0166b88200bb013080106dd85eece0a20a0b0585822e411960d0b15a1640261a760cbb0f9985ccc3f460cd2fff8c5ecc7bb617bb0fa9b9bc3dfe308010f548234dd9e217334f38828a412520cbb055d82c2c1a420c4905058242c1796c2f10fb4829ac16d60cc106dab48c3a7e30b3d4f1864fc610060e2d04968210d89e23fad06736f7c614d61f6b0b7285e53dbe31ea90f9992ab43f4608930fad8236c19b63ddb05058242c16161eeb053d82f2c161a17f305da9b43393e308010ffe832ec15760a0b04858302c11361f5b0f4d82e04193a0a83048485d4c2f39aef1865982f4c2fa617b31eed85eec2ea6e6f18585a79c34de38af10505832ec955a08db056d8242c2e1608eb04b5acbc315e30a6b0fb5acbc62dca0b94e978c30046ada0b4126428291b85e3080105c08302c14160c8b04658b8cbd9e308cb0f658282c11161f5b06dd826ec5e224785778087ccb89e30c0154788200bf1e31f87072383114108a08e5053c6a3c63d9a16cd1b2c623c6e69a1fe8f878c282c19764f84e878c232c1596bf71050582c2c176a2fbd30836fdc6196608cb05658282c16160dbb06f5bddc6cada17b2dbb8d42a413f9d7718fad8336c2db60a0b05858222c11960bcb0f859160336e347854f38832ec13760b0b05058222c17960c0b0f659160346e37f21104e8221c150e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbbd986a9827fc173e1fdf067a826c4145a538d057c8395416820b270630823ec3ff583d986008200c149a094d0bdf8327c2dbe0ced067a82be47f2617a6eaecc7aa411260da30fd18bc447bb61f5b046d8336c15b6d77105058242c1616170b0ff585a6c14560a7b05e582a6dadb29ed90fb4823d55db19ed986de828244079aed98f3e85fcdcdb20a33064e85e73adb30801056082333cdb30801048487f24ede60c10fd6cc30d43faa179eed6cfa36410021ea90659abbc5d4124f85065d82aec13760a0b04858222c181609cb053587dac11360dbb0f4d87b2c2dca17b322c0a09a416ea0c9d05908bb4c1822c6710fb482b041b7a0b9cf46cc32cc1b462f110fad8236c19b60adb05058242c1616170b0465832ec2f160b2b0435823ac3d5617bb04b5a6d642dca17b3577882dd54de22ed376f89d9fc11f20e45448466d6611a6aef10b996ad6712e253093f0e62d67ecb2c558f9acc7b8c980209db06e98242c15761f32e1acc32cc2f663ddb3707836ebbab3090d160e8272c17961fcb050582c2c1116083b065d8336c10f6a858e2acc2a7544b18559dcf49dd748fba6af705fe6656610021ffd518482134189a0b01064098e74e7f6091b058d8282c16160dbb06ad828ec58f60bfd040687b5483ee9368fb2cc7ff419661f03044185e4c3f2608530629836cc17661f370687825fc1a0616b3047f8247414c6083d38b4a27441a65a259cef4bf065f432ea19668ca12641966885904868b07413960bcb0fe58282c1616088b041d832ec19b6087b0f99aa164123a323d06c96a166125e09bf7084621671b32092f067f836fc137e0b7f51cc838741a3a0ae5268497124a71a979905aa838d4186a1fd542e48313baf33bdc9051065e6619668b9955cc95145b6321edf0f75aa34414160bd317816ae6712d217c950a462e6617aa0cd50f6aa85243dbe9a71072f68e669ab2b36124d193484994e23dd0505820342ffa7ea705fe63666123a4d5940cca8c2448f6639d048d8346c1636171b05058242c1616170b06dd82eac16760d5b0f5d8b1ec2ffa0bfd040687b54d54d8199840087ff41b021ed904ec8376417b20a2f0f5783404110209030b81aca6416aa0c350fea9949c3d9e0dcf4134bdca478a609751b11ae7a41b25b299f14ca25a42f928de8f14cf52643d520b2f7b94afba553d20bb50b6282b942e3a0e1951b885ff48fba0aceea4cc33543daa0dcf0f67970b4165d849984d196c34edc22f110fad8236c19b60a0b048582c2c3dd60a7b05e585eec583aa309067f836fd6e327cbd05bf82d5419aa1ed50f6f970b41cbdb719870e8224c16fe0ae5268497124a71adb1905aab4c63b63333d3299095144971a0a9f0ff787b7ce6f60e5ee98cc32cc186a1fd5072f87b7c2f660bd305ba85fcc161a1e7d06da8ca839a330ddd6e0ca686413465b0d0ffe820f4147a0e3306d187e8c1266092f067f836fc189e0a83071ab2c243eb608db066db4fa5bbd20a0b048582c2c153e1fef0f75829ec179617bb160e832cc2f662e1d0fba85fcc161a1e7d05da8ca83f4331f2f0fdfa8c242efd9a19d50cba866187eb1d0d50ce306414b20d59160e820f4125e0dbf04df8313c703a0e3573847f06610021e817bb477066123a0dbf051e8313c1c6a8c88c60cc20f4147a092f067f836fc137e0c4f071ab2c255bd2dde90ff78e0746c06723376d898a0416fed3e9054f8b4750612083b061d8282c12160b8b0fad82ead2e620cd50f6a87b7c1cbe7aa3056487a2475ba0ca905c68341c160e1e7b06bdac22413f617410be6836e448061751051074fa79c62360b15298221c150e1e7b0bbd8391d5ae1dde98472b34233bd308010540b3da35bd3083d0497a9da31bd308014fb483604172e09b7051787abc125e091d26acb67a373d3d2690659767a6165ef7290ba2a07a353d30dab05d585eac1416090b05858286c1a360c1b061689aeb03d30ae575747fba611a296e8df74c32cc91464e3d06c985ff41ab647dd0585b09a42d764a08cb74c7aa41b5241a3215195a84c9460dab23ee8282c58f5eae9856c85c749a12538d2e248a644180e0a070703879ec1af6177b06fd8221c18ce0987042387e9c2e0e1fe76a74a43a5c9d1d4e98b44824f42d51e4e98600826a41006b34905a087fa415620b4964a482aa42e5208430fce82174118675c8c874c30041352872905e882d043fd20b49049e82aa33ed308017bb4a5da59ed316815184820dbeed3080104c0b5da746120bf6cbb4feda4123aa769867f836fc137eba48fdb4fada4994e09bf7f3498e73d6d30bf5040687b5526d2f651067f836fd7491936984df891ecc73a091b068d82c6c2e360a0b048582c2c2e160dbb05d582cec1ab61ebb0bfe9aa9c17f9a569b1ce8246c16360a0b0585836ec1ab60a3b0bd997c8c17f98969ef34820fc3f7e09bf0fc7820f4123a639d05eabf9a612365751058d779a610021ffd5f1487b6417b20b9704db85f3c145e1f2f0f578240c111e092f051e82f54123a4d592bce9949c15ca1fe35654af1a5cb51d269e134827cc15e6366d05fe709a648460cb2c134c2dd417a634d4de34c3004165ef7290be882f442e3a4d0929c69712416820ab14fd48a64486f20c0705038381c3cf60d7b0bbd837ec118e0c6704c38211c3f4e1fe706a2b8aa52892caa90567830d43faae0a8cfd4c200c191a1e8d06c688274110e0c87054385a1c3cf60d7b0bbd823ec184e0be705e38299c3f8e0ac706a287e94159efda90b618210c11460c1d0b3e91f7417f9fda9840185c4c2f0a0ca304fc85d8c1b9e0de50661825d42e2a3c530f67796a618020b2f0b8e94e3593520b41104e82ac4110e30b905b8726a61802171d268494e34b892299121bc82d04180e0a07070382ac43cf60d7b0bbd837ec118e0dc706338261c108e1fa70ff3b8aa595521f0d0546830d43faa0d850f67a24a41b9dcaa9860085e14eea608610ba2acd24cb61e2a984d48200c170a16c33ba98210c2e8ac94959a487fa359530c010bc0a1ca5be520c8d06c688274110e) (ReplayFast.packedGroup 6 0xe1d47fc87bfbe28b08017a22b5915ec8ade450b40822ddcc8a0e1d47fc828dbbc8b0801750cb911413020b0f4922ba423ec8b0b9704dbb9113ac8b0bd70f7bb9113cc8b1ea94522835a5b48a0e35059ea7113b48b099706ac828f4de4609a3461862917d432e4450587a09c5248b0b55071a830d42d6e097706ac828f5d9e24f5ece22f3115d4328c45722273116116e7536c622c2c3d04e1f445857f82c7415ca9445c4b8b6823c88bea1955c28296412b20d5905ac82834121a2c1d04e58282c13160dab6022838742dfaca0553c2a4be3808bef850fc6879fc3f1e0bbf0f8eb0013df0ba785497c8377415caaa052d5d838d5fc0a8b85748469e16145e1eaf044798684119e0b2f071a82b94841dab85e60287c7527098b85858e827fbe70b0b3d2e07a3ec3a70b0d070b5464e1610021ffd054ebca141b021ed906ec828bc3d5e170340c28268dab098d85a71e9228d730a17fceac2c38f48d7a08a70f3d8221c15ca209d2e396e6161cb6095b06ad8282c12160b0b04e587dac1b760b6b04ed85a2c115616bb28ee60616165e0acd6b42bda141bba0a3d04479703c1c6ad3f0fb42d3565b50af728eb42c2d5417aa1ed5044787b3da7e21e89410291523b50bbee97f74b4014c5e20ae52404a95c3e50b1ea90ffe832cd510a0b036502828f417aaac053293afba5f80a17fd05fe8b1ec12320a19105d8282c161a17b30465832ec17760a290f998242c132a08bb0fe96a217720a693351cc83775540afe05052782d3cf46e0acd6d04a09c4114e0ca705aa82634151a0c351741879ec1af6098f0b3d8221c3d8e1fa73c0082b8dea0aed050600826a4188616e30b47a8c141c4a1eed0f5c87ef57a09a3058600826a410620c315e82c2d043fd21ec936b97b416c91651e777b09c79c1bf9f5058f5487ff4180651e71c0e9c8cc9a8ee9895c9887da3720b09a31788bb0c419b60b0b05e585eed020a7cbd05aaaa81504e20b4f69f8827fb020b0ddd30be7f8161c6a827106008200c15660e5304a9bb8c4145acb09063683734a4f20b410f3d833241a0e1edd1b0585d9c68a62a52d502dcddc109dca058fc6879fc3f1e0e35059ebb8c48d7a454978e8a081611b24826fe02c2d6c8fba170b5cf4838ec1b25ac0584d19901b980b0e1d068eb90143f1a1e7f47fc82efbc80bbff96068a6014131a0e35052782d3d56b19805e068b3824169e09ff057282b641a7a43fae802c28bc3d5e088f0597b001690120e350572be0237ff30a3d05eaa9fe4145e1eaf0597a3fe690120ae544b893424a71a0e3d19f169fe63d52bc4951dcbcee554f292f961fc836a5e7f29bb955bc82c33e7f31e7d407cab3e4c20e0a0b05e9bc34387f31ea90ffe832cc3ed2fef9567c82dd417a60b0d06da82464176a90095378827f4141609f305c5834ac2d561fab0fadaf7c41c8a2f11255682925121216bb047c82c2c18060a3b79ac87a4bfdf31ea90ffe832cd59f217b306dd82eec2f760a0b048582c2c10760cbb042d87f6c19b69e7125568bc442fa60a8304be8390c13fa1e93048c8f2fc1c2592f984e582f2c3f960a0b05858222c10760cbb066d821edc211acf98f54832cdbef20da30fd18bc447bb61f5b046d8336c1416090b05858232c3e960bcb407c87da5c1f20bf30b7982c341b6a9008f07cc20043d52947904fe603e63d520da90f3e9481bbef31ea9793c82c359af20da955bc879f413fa61072903bf74416160a0b06cd8336c2d760dbb0485830edc211ab798f5487ff4196617b36ea8836ec2f7609fd050582c2c2d3208cb3f03a79c414520c030ff29153b9af31ea90659a65e41b6a1f6904e58372c1416090b065d9481c10b66c5d0f99665e61966c1790bd9836ec17760a0b04858266c10b6fdd104be827f382f30cb3573c8282c133690097ee885bcc13f9ae79840087aa41966174b04e587da41832091904fe85bcc9f0a09bb044587b2c1452c47904946a9e63dd60deb7edc82fabe4f308010f54832cc1bea9bb9423c82fcc3de609fd27c2832ec2d7609bb050582c2c1116174b308387b2d28f36711050c828a588f30d2106a4611e63d520cb30bd9836ec177617bb043d8282c12160b0b04458232c1c560cbb045da79c43f961f330fb4a3ee43ea60c096c049a57ce0a18fb98ffe9153c18061fd2ebdcc300410060a4d04a685efc2fde17d138cd896f415d99bb98f54836a411ea09996ea8827f3e773dad96aecbbae53d72e9b946dc68ee61cb60d5b05adbf6e614160b0b0b8587d6c1b7616bb071db84231b730cb34adca24e43de6f0f0cadcc7aa4196617b305dd821ec1216088b042d87f2d0c11e9b98f54832cc11ea0999054c85ecc1b7617bb050582c2c11960e5b4f38828a4133a09fccf5cdd03dd571eeb984008234dd9e20d092b30822cc14520cbb055d834841416090b0608829ac16d60cc132467aae618021ea90ffe8200c1966fad97a9c85ecd86b20dbb05dd85eec10f60c0305058242c1616088b0465820ac3dd61feb0b4d820ec1976086b042d8342c19361fcb058687ccc8b020c9d04e98348c1846d6d90f4982b8de6b20ac57304889f415ca1f69499c859f419fa0b9d0484830441c42bb39072682534193e09b10bf68319cbd5e0a66dd9cc30059c1209ff05cf87d7c3fbeb40929c682be44b4a1784c99cc2004180208030559827f4968e09bd0fc48348507b20c11670485d0577b1f5398f5487ff41966ba39449c8282c197608b30f9985d4c2de60dd304fe82a0c1b7a247cc49cc7aa43ffa0cb306058272c11361f6906de827f42de609f327c282aec2d7609bb048582c2c1116081b0f4d828ec3d969ed90f49916041286d6d8dd1cc20043d521ffd06d4879f413fa09bd6a1c8282c18561f5b063d94414150617530459a6dc41376e6d9044587b2c14520d21060882b0593e1d4398400830043d521ffd0401832cc156608cb057587bac10760cbb0586822cc3e6617b50ba98267413a60dd3057982a0c145209290f498236c3f120d21064c82b8c118a090b0608821ac2e8236a30572a0f659c12)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d10f9487d244ffda49584d4822342d1a098d65848d82c1a0e0b070b83879ec1af6177b04438261c1c0e41bb0ff4b025617a26c00c04aef45416de3fe304ff9c1e41baa0ad9688a828b50e2a098d149dbb8c46c160dcd3b05825b30e2b5e83658a907cc1b9a1e7b2b6585b44c5e5cb15ab799d82c86f21f0d041a9a42c13be1e7b7e8a8301cc065fd15ab8392b1b7a2b0acd7a8a774561682167b0f3d8341c2d529f6105547d456180209a91d1f8229c194e0aa744b8879ec1af6177b05c6822342d1a167b04438261c1c0e5506d88adfd9c846dd115cf0aa0454103e09ff249b9c1e3022bde150b47833952889de15f718b68233c2b098d06c698eac103e09ff289b9c1e36c2b0a5906ac824341a1a2c1d500a8272c17961fcb06ee820f42fba16fd050582c2c1116083b066d821ec5e222bed26118fb0c3fc687615a0a9970c2d1e0c4f383c87a3c16ca6abada0ac7c3c10ee1eb704079580414edc415860083415ffca094105db827dc2e1e1f0f780aa8c242fedf015865682b94101ea7e568d2780579a428b60d00ac24341a1a92f9160e7ff976e8a0c650532839941aca0d0d0bfa830341c1ab0e5070e8247539ca8be4d3f2cd94419ce1e7b0453b682377cb08030f5c820c43f0a0e250f7c8fbfb17cb93e50ff78247d56b2081ec9f2c200de5ca092f0bbf820dc127e0cff05fb826fc153e0b7f10e1823fc2fa2b409268494e348d720b7106038281c1c0e1e7b06bd85dec1bf6088704638319c13f609870ff3882754dca0c4f6592bdb951dca1f0d0546b8b9494a60b8504898fcdb1dcb96e51a097db962e821eb90be6b5e632dcb0c0161a482d034dcb0c0104d4838d4a19ac709316c82d046922b9490ff4b2524e2b9f2e5e972a511413fdd2e5c4b29689d1861e2e586008200c16824a530b7c8244c50a61f84ce72c300410060ab30526825342fde0c9f0bdf836fc136217d16bdc82dc4180e0a070f3d835ec110e1fa7104e85bb411e694e0d872e6b159eca1f8d0517830fc18feaa05051e82a759a4209a30531a30c41b7dcf65c8d2832b562ca0ddd051ebad950eca091f47a285a3b0ecbcb6506c682b64413a0b4f29a67ad96173e8f450f4772d96100664cd05b18358c1362a36578b28210b46cb0803055987df414a60953043982d3c1c6acb091b058341c160e17070f3d835ec2ef6088704c38259c11ce0e074a848c04c92660a7d0fd68317312cb0d8d2e477c596988e0ce6d8b2f85943cfe6f4f05df785973cca1f2f1df08396c14161f5b1788aa0933ccb08015d32a69943d020b0f063b859dc153acd214c3885adc1c6a0ad9059eaf19374cb08010540a269334cbac65493287abc169e0a9d66909214c1346617cc932e2694119e0acf0447838d415b2520ede32c886471a2205312e88da4b58cb1ea9065985f25c74a17350be782afc2e3e09ef054eb348413460da30fd18bc443eb608db0b6d8282c1216088b0465838ac1ad60e5b0595823ac3e160bfd0b3eade94186a1fd50fcf9ed7c1466530cdbd2d749c851e708f12718814c11be0e473b3f879ec11f2167b05b383654172a4933071e87e2413a671bf04ee78e97bb4a89a50f578233c159e5c8f2217776963faa89a5040087ff413b20bd90680822041b9e62f154d28282c191608cb072d8304417fa40e936769fa13534b09cb0fb58f0cb134b0a9d66908268da34b0e3d3e3e646963d5209a94ef4bf065f432d32506c687c34151a0e35061a87f55e64ade256592afc94189e092f067f87fbc1cbeecf17f928368c3f460c93178889e0cdb3a1f5b066d82b6cab4209bd050582c2c2e16167d0715835ac13360e5b05e585eec12d62c7328f098c3416fe21c34c8485f4453227df906038281c3cf60d7b04c3a4295a4621ff1050c87c6511e190a58bf282ef4145208190fc49fa43fe4b0a9d76206fc9610021ffd0659a8c2414c61ed904ec82f64111e0dcf413485ecc1b760bbb043d8282c1216088b06b5823ac3f9672dce592c20f4147a0c4ef992c26fc107aa124e992fe4941bba083d051e8313c19fe0a9f0ff782b64a19acb091b058341c160e17070f3d835ec2ef6088704c38381d2a12c0e0fc92e8495d24a0abf5812af893d24bb125789287abd46120cfef892fbf157c49b125f092a8c243d5e8e24f092c33fd1c49a125841f826fcb61ae7c531ce6f897dc4ade258be7a8c24127dee25c7128223d46120c4ec712c20043ffad82504ec82f641206170304978233c159e0a63059785f45784a0bfd71128282c3db6083b262e9c37d84d1e22584e587dac3f36515d0b8e988cb784b0e5b04ad8356c16b60a0b048582c2c2e1609cb0fb5836ec16d609db0b45822ac2d760e3b28ee7609746121fef6412aa096153acd20e412c268c7ec624e31c516c0962f92efc50f54832cc2e6a1f350be7820fc3f520a6904d9b9643df8b08010ffeaaf14109a0c4d04df96c34155ae7c5848d82c6c2e360a0b058585c2c1b761ebb444087ccb578b08010ffe8200c15b20a9d6362a8c2414c61ed905ec8340411020b2f046782b3c2fa250cd62e2962a43d9e16b938298c96411861ef97460717163d520b53676285ff417fa7a3d050cb7b14102a0d6b05b585dac1416090b05858286c7e060d1b061d8376d7901dec58f6785ae43f6a6d2f2f3d73b1612b60d5b048582c2c1036168b058d95bed0ac1c6c5849782a7c3fdecd2104d194333358b1ffd065987c0c110617930fc98214c18a60db305d987cdc1a1e097f05018367c1c3edf450b99832ec157616bb04dd8282c12160b0b04458302c13961f6b049582dac1ab61ecb298682ff42ebe0c350b5cafd1411fe424d06a782b6464b21679057c8fccb7e8b5c8f386777d161bba083d051e823fc1a9e8f45ae07838d51f61b7458ffe832cd16b20cad78a287c0c110617930fc98214c18a60db305d987cdc1a1e097f068185acd928a8345071a82b95e709834586a783564147a0bd5252485ccc13460cbb21d68282c181609cb0fb58a6f415cab9450f8ebe0243dfdb9458f5487f542fbe7a8d1f6987da3928b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e713a8368fd61bbaa0152653824741c7a1f7eeefac2badb0aa16eaf6fac3415edeaa01564da91d1c94ce16ff0fbf838741c7a0803477aa5ad4161617bb40da8d1f412520acd0ff8829741cce096706b3879ec1af6177b0b3d8339c194e086706368cf8c19da08a3782a63bd74dea094efb7ac37756deb0a3d041e8253c3efea6f58fd882b65d5ea7c7b160e8e074de7e0a1ef57ac38742dfeda0905668229c194e1e7b06bd9e66c3f4e09d1057660bd7882ab4f50707831fc1bfef4f57d0c6b3d61ab296b51636827f3e9ebac75057f6d3d741ea0ad70fbb833dc2f9e083f061f832fc18dede2504b28398c1baa467505c782cfc113a0d3d5e8a643d68e620a82f07adac1cde45a0f58ffe832cd36ea1f93042987cdc1a1e170f04bf823bc12ca0e6306ea82ccc19760a0b04e58b074ba0e6a59070eb66d43dfd9b75daba87e341bae16f704fb839bc12ca0e6306eabd5d4137e091d041e98e7412360b1b050582c2c13960d5b160e8b1ebeaebac7505df6d5d610021ffd733a87b6413b20b9704db82edc145e174f04b28398c1baa7e270b95822ac19560a0b058585c2c13960dbb06ad87aec583ab6750f99bc2041c3a091d0597b66d4125db675841e824bd58ea0b2ef33aea9d42d2e0bd74ef4ab1d4146dba758609835e415499a75869c85b8c1389aa75c63a833c43deeec757bb46c9d63ffa0a3b0585822ac2d7616850542822cc3e661743069188dabd8eb1ff7563ac2275b369cc7586ac828a318ebb6156e9a828f417aac0754dda821dc12ca0e634b5aa8ee554f292f964da82c2c147617bb775a8d1f48b02c3b5231f859f4ca0dc0758f54a8c241ade0e6304b2a5ad54772aa79497cb26d416160c5b051d85eeddd6a347d0714824a48b02c3b53aa394843376bcb352533a8ee554f292f9469a83875936a99b556dabe6d5876b96b505858316c147617bb6f5abbad468f9adb58f5487da5f36a96b50585828ec2f76eeb51a3e838a4447a7546fcdac25bc16ded9b58566b9ad3336b0e6304b7833bd4d69c9b5846582b2c3d960a0b05858222c3eb60dbb051db5ad3036b0c0b0505820eddd69deb58f54836a4f121eeb5860587c2c1416088b065d85b6dc211d6b584ddb84232d6b0d0b213a79ad61c7af514d35ac200418021ea904d48268c5e220e6305498ff8c3eb616db05058222c11961f0b6f9a82ebcfc3a08a7065382a9d12e21e7b06bd85dec171a168d0b3d8221c130e0e07685a85d4413a20bd105a087fa41c420899673882e043ed20929066082ed41789d0b58600826a41ae21eb1055887fa416821fbd18d177cd619ca17d12ca8a25c4e112538d21c68ae04140e0d7b04fd87e9c180208030566829b4125a0e2d05a0b94d41085cb3586328259412de0cef619a8268c153a0e3d244170cd6153acd2105b7838752889dd35e8cab24d41c7a8534d69ac2e2c3f568d10c69ac36adb0aa0baada9ac35e41826306d27a3794d6c4e609e30fce87bb30a6ba3092f107e4d62e560cab050585c2c3eb60dbb6a24724d7bc6a4a67063282594bc4e087705b782a759a4209a30531965441addde35870e824741a3aa43504b7833bc10ee0d6f054782dbc15b2fa350f66828b568a9fa358600ac155246a0b55066a87b5410de1faf224d8232411123792c91ac3004159af8551a5f8a8fcbc4e0baf0496aa9e41682538d0b46826354ec2ba553fe3821bce6f61faed21ac25941cc60dd551dcaa9e525f2fd955502b8b5416fe09ff052782b6557aa168906e6b3f557faa098d77188c0eb7fab08f15dea85b4413be083533ad73f56140e0e0706bd85dec12ce1707055387f9ca1361f29066e831b377ab78db047885a7c3da2add4d5eac3005fdaa5c7354ea820d413becdd505a0859ec3cf60c070fb89e36c3d62169f3702ab757fa2a081ee6eac200c125a0ab10fb88301c1c0e1e7b0bbd8269c154e0b6d06369a26c139a17231d2a6a7561802080318e082d0415622dc11166879ec2e4609a705b69a26bfdab0c010446826343eca0ce5771885a7c103e74737e8a8277d4daa092d6e8a69b561802080306368273474aa0ca30f91b4b541682167b3eea879ec3d12d384e96ac2ac4119226ccf16ac200ddeaa0b8d056c833643eb2209d062782d3cfde2088706439c224a71a1e7b06bd8cf8c180e17a70533b4354547e16cd0f668210cfc0a1723055887fb42eda0b70e86ac300410060e2d04968e9541682202d04618dc741bda0b70f7aaef454189e0a9d652aa6d54131a1f0d15c094e3486f20c070703879ec2ef6170722b966d56180209a951aa8ae04a71a4379070382d042ef61707290068d5618021ea904d4832cc2d1a1f65067282a7c3fdefd150f6fae95416820ab10464a1e5415521e7b0b838221c1b0e177b0703835c417a2657b0ff4859f4113209fd0fb482464161a1f750bd98fc0c2f761fbb050582c2c2e16172b06d5835ac10760cbb0685839ac135669c735439153c1165ba558b3da6e543cf6449b0f43b025394ab09d10b44b4955492a08f0e92ac301c140e0e070f3d835ec2ef6088704c385c1c3e5209a90fa4b8a243fd25c010ff76d15618da6ecb0b538263411f67acb0f83931cbf0ab897104c6bb8c3b0ab0a0b048587d6c1b760c3b055db8423e0ab08c31d2a6c156180208034dca82d04125a0ab143ca879ec1bf60ce76bca82634ea0e897148a4831b415860842ebcac2aa43e0e08fb0b53a2e5412d9879586038341c5702098d055466e562cf6538d0f3d826347c698b9586008200c18da0ac30f668210c16820ca3055889b33fb2b0c0104d48250413e20df10bf887c3c3d6e17f7040782b643e520d070f83879ec11f60b670b53a6653b32b0ce523236665610060a2d1d1f87b74c4c20ac30f918e953a32b0c0104d483774107a17dd6b4a827c41be21eb70bfb8203c159a3a3f056c85a9c47fa1f28eb4aea815752a09652f13835bc151e588505b76ea561352b115070e83475012acb2505bf82b65492a43fb29c68ae043e1a0a8d06038281c1c0e1e7b06bd85dec110e09870b83915cc2d12) (ReplayFast.packedGroup 6 0x3d6d1f619308c2e7e1fe30f8f826c4c909846d8600826a5175a2c1d04e582f2c3f96d78d050582c2c1116172b041d8342c19b6087b1eb68fb0c17264c230ff182b8cf3060a611a7da6a341ca2095106a8830dc16ae095705b28ed54180e0a070f3d835ec1b8e1ec71d4162eb63d2e16b74d4683645eed193add6d6833c43d2e08f7050782c3c3f6e16b7071aba425aed1adad960e8272c17961fcb050582c2c1116083b066d821ed7d5a09d7057b87afc14de178f071a82b941322a015178883774107a381d0b9f834fc1bde38d16cca6fab76e9ae6ad2030a6a34156e0c37052b8bc4415ca4c231c0e9693bcd5b0d973788a6a338d5b1f8d0feb87bdc1bee0e3f053fb92b414b20d5904868b07413960bcb0fe58282c1616088b0b95820ec19b6087b6068b5e347ada0d9305c99308c3fc679830530a1d83c95bb72d06eeac2b41a0a98ad051eb62b62fbab114cc56c30f4bc5a084f05309cddb115b084f7856c36455409b0adc85685f2581a190ad851e8213bc15be73124e8be0c5c2e21f1f066f837bce6f6085ef796c2c757319af2d848987be43cf60dc705d26dcb7da5a0af767a69299c2f1e0e355ba6abd341a7e09a3178885e4419b60b0b059e82f2c2f767cbd28d0833543daa16a7066f8217c11f60ac90f448d64bda5b4a675ba6ad4b4186ea52d5c966d4b7351aa52d0bfb836fd7599a52d8bc8be4b59e9ac1ccfc96f3d341b2db92d8600826a5351a0c41072882d459e9aaf4d04d18bc441c6e1f5b36908282c159a0e5b0bfe826f4c4c20b1d399e6b8b6180208030bec87f6410ae17b7061782abdb85a4a675ba6834bc15cacf4d0647838d415b2178507238351c168e1e7b0bbd823ec110e0e070f8387c741a7a2ac0ee16c2985685a1f4f707a93934191e0d9106976d0b76e9a2212ea16c300410060c6505328399412cadfcd0bec87f64107208570bdb830bc155e16cf0fa78333cd33effcd1109826451b9a0c8effe6c7e141346cb4cefe6ebb35eb9a8fcd0feb838fd35198fcdfee6a6a3415ee1ebf053785e3c1bde1f1f46e6834fda79a0d8d65a68268c2e7e0e3d0be882274159a3e20e9e6f2d341346e7310b9f838f4d3a183cd8bfbaeb33fb9b0d9746e6830dc153acd2104d1838f4f4f98dcda29ea8733eb9b0a6140e6b6735939a0a5706cb82e44db3a0c370649a8733b39b096f04278de0cdb9aa1cce4e6e3b35839a6d9d0649a873453060b915d6668736195a80d0e0e6c253d019981cd853785e3c17226d9d069f8324d01a1aecd8be4add35ed998ecd8fb7b2333ed9b0c012030beb3414820ab7061b8295c15b25a4efd66f6b359699bacd8fbfa0b33b59b09a34d4682bdc1c7e1ebf069f829bc1bde0e35056c95c842e7da2cd86568258d01a182cd8ffea0335919a0b03073782595519a09bf06ea8398deaea0a6152668b06c3f1da4cd86599b674875a1f33057985ecc1b76afc1043d6a3378e9a0cb2e466edd3494ce0e6504b2835bdcceacb4d05309f41cbe2180cd8682a1d3505ead74d5ba6b3d344305af4d854ea8e639e9b0bd5349982a756861b74d8656a8c23ae9ba74d06569afed32b1a74d85c8826fb8e9b6bfb52b461d361cca0e0d417a82985569a8b4d65a66ad361722f324e5a6c2a75c0298b4d85318324cdb3a2182e9a6c20043ffa0d810b6c87b6413b20dd90fcb826dc176e1fcf0517822bc1102170342a6825942e9ea94d4d4682985ac99854de8a6aa5342e9e9a8d05308398cbd09a94dcd46bc534147a088ef8a6c5e44107a092ee8a6f29342e9e9a8d053095d8417226b0d05ea9b674125e564d42aca3615784a28831e618b1ebac9b0cb3053283834aec243ad358693e14db3a0af3613466936123a092f5526c2e453519ca4d8f548341412cadf8d070e82474165e092f4d46829841b220b1115198223c2cf60b7b04ea879ec2ef6456d060382a1c2e5608ab06558827414160b0b0b858272c3f561f9b06f58356c2d960e296f5a87da411320a99064c880b4114a6e4d056777e361baa5f50cfc6c2b5c3eee083f065f831bc12ca958d12c975e36179668831c0e79e361966eb8d046d8336c12160b0b043585eedb519eb8d86598f5b57b1a0df50fbaa0e342dc617b31eed82eec6a2aba74c1c6c37145092898cdec6c7ff56a6a0a834d3a836ac17560a0b0485836ec1876e98ccac6c7bac1bd60a0b058587d6c7ada96b4dcc6c35b412da16cd49f87a6363ffa0cb35a9a91b1b131b41c70f497c63619660e457bb887aa419660db50bd987da46d461e7d064c9841ce88e0d093ca3b31d48a8e347cdb46c7aa419660bb50bd987da43cfa6506c346eb3d413fa3e6d1eb676a366d4617b2cd46c26a4156682f50b9e832f4157a16bd0f5e834dc141e090f045787cfc10fe0a7f0bff87ffc18e6bf0d604687dbc1c7ae48d071ab84342dfde48d84a782f55be1a0e65050f85bfc2fa2089d056682bb42f4e1fa70f3d835ec2cf60ce706538d94467c5c08d84b28398c1baaedf4df86e8c243efddf0df8868268c1cc62f11053187dbc3eb60cdb0fbf8282c16160e5b05e58b0741c7acb0d04a798cf41c3ac7f50b7f72c361c6a0a2d5186879ecf3360dcd5ffa839b3461b080306838391c114e0e6d04e6837352a1a08434c86be3c4188a1e8905c685aa32a1b0c0105738279c1af60afb0bb3833ec4e6616dccc86c300410060bf90b518810c1681f10df6fa87dbd47eab6f57bfa7843610060acd5ffabe035d81a0e6d069682cb5141a0b8d7d06879ec19ce799b042185a242f720a5d05228c0f412cdfa0d84018391c1cce0b17052283174b04e2bfec506c200cccf65fe3042185a24f3367e8b0f3d8c3541c8e0e6769788270c18b9ec0d9b28999ec6ca217ad067382b9c3cf60d7b073385d9c14ba0d290b6e7e036180217130636835b4165a365105b18339c13ce1e7b057d85e9c1c2e0cfb0576833b46f7e17e2dffac229c194e1e7b06bd9e66c12ce1689052e7dfd7402a4ca70b7f83874123a1f7f63fac2b94159a0a2d6d048229c194e1e7b06bd8319c19ce1fa70bf68d94415da))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x202d26836f8f61352081905da87fa43fde1eb15dee638f6161a09fd0f3a955a3ac7b092f048ebdc73cc7b0e5904ac83565b47a0e4f5d1ee93759ed9da3dc51e820fc197e0b8f526eb7893147bac3d0ffe832cc3f2608530f9b8343c6d4209cb0505832ed351a0b33073197383587b1ea94d4682985507a0d9104c8a77a5f8321f6904e58282c2e56456d5736824742dfadd58d41ef0074111e09970b5b87e3da07b16fd500a640f63dea202cf01ec7e3417ae1ef70517830fc18fe097f7bee835641a1a084f7856abc73efbbfe9d578ea22b417aa9a8d053082e4412defbdd8731b637377bb0ce5111d76f7793ba09a8cdeef937567ba0a7f04278364415b2608ad9eec26a5351a0a6123458364416220a91151983874149e094f0b3d825ec16f61e7b06bd85dec180e1e870fc385b1c170e0a4705e382a1c198e209d70ee941e593bb0ce50be8888ecf29a1eb1778e87fa3c3bb09a90ba2835150dba1e8f7e8a8363dcdba1fe91016820643f7a8add20428263c136a4d86f36ec2df43d6209c9326c61b76dc9a1f6504d8880b416fa1ef5568482724fa8d8add8f548ea7539ba1f6904e582f2c14160b0b0b958336c150ac4dd0b4267376135208990bba87fa4405a0b0d0fde826d4810a098ef26ec7add49bb0d914d467137610021ffd04bc835e521e9d8dd8400828f52d6ac9b5593abe4d416160929071482a142d0a17bb04e082a85dd6a0b80dfaec3004100616d90bec87f6410720c390bcb8215c1b6e17b70417838bc155e0d830bc1b0e743e9ef25d70ce8398c1baa1fb1772eb1574191e0ad97eae834f42e5e089d6eae7f576199e0ce5652e7757613520acd1b81879ec110e7e3b2e2387fa42d9efd1505e782bd4cd0dc55db499828f52d6a0e1d497cb26d54772aa79058585cbc147617bb6d04bbad512e2347d2346833943eca0e290667aee742d9dee5d8f5482984f10e0c8f051ea5ad525f2c9b551dcaa9e564ea0b0b071485eeddd6a458161da9d51c3ed1ca5d8b97822752889f25d85aa826341b1a1f0d0546bf1741a5e096323a37f176195acc5d571683774d37217c96c56731761c3a172f4a2282984f10e0c8f6fce8333d79c27a47040c87aa41cc60a3d497cb77d5936aaa794b5a87da412520b0b0bba87aac18d617bb0586bc634ae89df9d8731828f564ea92f964daa8ee554f296b5071482c2c2f76eeb52346aee741c7acb9cddcec7aa56d1a5fc7054cb0ed43ed1cb9d8b8985b3ce10e0dc70f3d8229c17ce1f633cb070e77c33a0cad46ce8263532daae2d070e8884d288a172ec6cec26a444260ae50bc28391c1a8e1e7b0bbd8221c1c0e209d78ce838743ee2172f0f589acec3fd1f19dd71683774147aa19d0647786776e9a0d2ed0cec2b641322e8e10bc27fa76180208030632829941cca09650706b4a742fb21fd9041c8215c2f6e0aaf0fa785b3c199e699f454e834bc123acfed071ab2b83153b0b910bc28363579c1d29dc14e87b5c107e0c6f5526b7893053b9c9d0fcb85d3d349a961cce4efd2741bae17d70737b05b59c39f49d8600826a5be3a0a410fc88394412a21e97055b8295c16ae0957404eafc74b49e0b91056c915e5a85a0e1d05b88301c42a23412c04ec3634b49ebf1dd184830dbbe3b9a8d4f8ec2985a3d9ef1d8fde902135e3b0dbf048eb1ab31e3ba309069f7dc76172e17cf69a675c761352a71d04f4a6a334e3b09a90559a6a342fd20935045a832d42d6a16d7047b87f3c147e08bf0539859cd223a091d0b9f834fc15cad51d0532839943e3e0def3847826c552da7a4f1361754762e261f7d53f2bbcb4154ee17124e8b82b42ef6a271553c87c9c152e0a3d040585e3c15b2178cc88eeb874107a0a3d069f85e3c15ca0ad9333d8d944b9f65472d70ef50b56e59ce1d8fc685f5c1c5e0a3f7f36a48732c3b0b9769a6798761002ca1d0b4087e44106e9a1d04b2ba873343baa1d750eea93418adaa1d86829299b943b821d0682825958d5a4a67490ec5f5c2dee09f7043fa0b33043bec1d0beb85bdc10fe80cd07377b077683ad42d0f4b87edd549a0bf6da0ef1ab5203aa41d0f4bbb4b3483b08010f54b40756a5a0cf1057885bc4141e0b0f0b5ba09c416aac9b5663a740763f6e8eccc80ec30dc17ee83ccd00ec32b59fd9c01d86ac83434132e084f044782e3c1c9e0c8f573673fb7abdacb254df6aefb58bda0a8f073785d3c3f6e0c570637a373377db16d90717add3337db096549f685b642f2e0db70417838bdc1ea0c8ec9f6e8fb4107ea8ccd1f6c20043ffaa2cd0f6c827641bb20b970fcb826dc176e17cf0517ad7b6115eb16ceaf6c7cbc3f7e56e16cb68393b8bdbcb255cf6820fdbc49b9edcef4b4d356e9a1f8d0beb85bdc13ee087f43a6a45b3a3dbd76d065682475addaaaed0b6c85e5c1b6e082f0717832bc135e1f4f6a1682644187a0c8eeb76c24d42dae08f70fe7828fc117e16bf0537b50b413220c3d0bc76abb71eda09914a76b4bb42ffea8ece976e73b43f1a0bd70f7b828bc187e0c7f0427830f5b3999cedd47685cf41a6e0a0f045787cfc10fee8ed04a7653b63f221e970fcb87b5c2fae0b37065b8365c187ad42cf476c30f59399a8ed8ffe832cd964acf6d5fb687e4c10a60bb30f9b8343c1a9e43ad0b996fdb73bd2fc195092b7895a69a80cce7b6c37fdf4318f6d873785d3c11dea308ebb6e8db412de1f4f0537835bc2f5e0baf052b821dc3ede2a330b3d82dec3cf6177b060382a1c413a596105b768db618020b911bc183444192229831109834fc186e1f7f0ff782d042cf60b7b0f3d85dec180e0a87104e8870c44760b7eecb6c30f54399996d871a9a6e3d2db0b0b3f7e6a5b640a621e30723abcb44dc5b16d844085c0d0a99916dff36b05b55cda82cce0b6c2475549a09beff36f79b4147a1f8eef36e6a34107a179104df6b9b610020a59072c825641ab2090d753685f5c2dee0a3f0580832043f1e9a8d05308e783d4db09a90559a4eb508da0cb50b5a823dc583a09cb05e587f2daf1a0a0b05858222c1bde083b066d821ec19ca) (ReplayFast.packedGroup 6 0x1ebf05c8838f5ae39d7438600826a415669543065a85ad413ae0af70617838fc2cf60dc705a085be4df21f34384d482acc2e261f7d4aa1822d4196a0a730b399e7ab7a879543049a85b5c11ee1fcf0617828fc1c7e08bf0b5fa2e0b2a870c010401b610c1a8216d90bec85e5c10ae0db70bdb820bc1c5e0caf0557826bc1b5eb1fd5fae829641ab20a0d04868b074191e09cb05e585f2c3f960a0b058585c2c1116172b06d5835ac10760d0b07358336c1356087b5a21a290c1b22e19cc521f40f5d8861f4f0572a090c13463b335e21834bb0487381d2611b2b8378879c430f8e91c1b38870ddd500a7b10e7adad78d26118333c19cabce0da21c38d4146a2f110fa78273d402a6a870b7e9f6e4199dd8438600826a5d1060a410fc88394412a20b5105f487a5c3f2e1ed70beb82cdc196e0ab70fc0ac7f55f05ef839b538d9435f071fb175c1829850f060d9105c88365c14ae0d5963c1c2755f7b98783861b824755cda4e4d38c9b3fb3d7078b835f8e832b527058b83852c83564121ad03d753664e0f750617c905ea828f5cc3aa3b9443e838741c6ed68346c18398df5058d83840182acc14ae0ae505b88301c140e0e070f3d835ec2ef60c4706338339c112e1fa706a382a9c159a0a6d057685bb41c5a09bd0bde8210c13fa0d730f61859f4148a1f85040e87f541a260904eb41c268df5060a5705728d94457320b70fd41cd1f5b1b9ba8386cb82b65c90609a36c41838741ae20e3706038281c1c0e1e7b06bd85dec18ce0ce70fd382a9c6ca2cc83059ebd20b9907080305d69056be9070803063685bb41c5af054f241c38dc113a0d71070385dec154e4e26ec41ee4b41bba4536f441e220c1bee0a7f701e6220f3e06170f0bffa820c3f62d1fd0f7f6820e18ca0a650732825941a1a0e0d6f8e67c0f0806d70304b28343563faa13d5f7e85dfbae07de03070e824741a3a89035181a040d5606cb030507acc0c129dab03867bac40b9607d303067887add66070d597e8174c0f2206fd0306acb840b46071697069ba47f4146dfd03cd46829856a06090f043f8253dd2060bd57dee87dbb6a07c50304fb87e3c177e0bd5497e7140f95fad9037dee87addc205d903d4818a60dd2070b9150816a40e16de087748fe6240e176e08af71fe6c40e3e7e91fd059f6440fa3fa1ff6f081e47f4149da1038fbfa47f416fd81038b9e8383d23fa0afeef01f0075427aec030fd8be80c126e0c0f0fdf85dfc77c20e4f55268356dd2da176efd01c7aa554060d6904cb828f5cc39aa038f54832cd351ae203069a82cd4107ee8d0f101f98741bbacb250bee828f417221f8f3fb39e8dbd80708010ffe836043db209d906ec82e5c136e0bb70be787cbd6bd984038be4bfff419e2169705db833dc13ee0e0f58fea400c123aa4dd0bfb6400f5cda9a8d570e83644107a17f6fffee6a3414c2b7fd0632829941cca0965068683835a3d9b7fd840087ff587fa0d810f6c827641bb20b9704db85f3c3e5e08af044085c0dc7fa854d072c82564121aac3cf1fec3475a3fa0b2ee1feed7f41bae083f0fdf821fd9bfa0d1d68fe82efb9bfbae6d490e820f45715b5fd8fd8ae8f41b2209916f12a77a5f832a3095f86835bd95fa0e6378fe8387525fa0b7ef8feeb9b48d15b1fd8686bfa73a3fb171d48fee4bf4121adefd0f9787efc1bfecafcdf7eea9342edddefde77e85f3c107e0cbf657e73bf63ffac6fd06418375c2dee167f48b6837541cddc6fdcd7eb2bf5ee3a9a4d06ea85d3b35fb9a8d06ea82f54b9c1cafd86ea82f55351ab74d2030b9ab325fbe63d4d4682985937a0cad05c88364415222a330588859ec12f60b7b0f3d835ec2ef60c070f4387e1c2d8e08a70bd38385c170e0a4705e38299c150e0cc7104ea35f581fa0e4f04cb87e3daaf9c0fd8f54832cc147ad77d0f9e822f4126e0c0f0f9787efc1bfe868d0bb775df61002877d6cbe82a043e6efb7cc3bec375d6f79fb7d840087aa5b2fa085106288294418aeb13d0731ac9d5f26a16850542828e42cf2ea7d06a28395dcf1a0d5704d89b935207a0da4c6bec5f3c171e0a3d4fc6755f7b2fa0ddd24b4828f4111e16b737888398d37b9d97d840087ff419668e7d044187e4c10a60d0f04778353c2e660e63065d87aec13760a0b0b858222c18160cab0f659a3a31cfb9c7d663e8223cde220e63593abe4d42d0a0a85051c859e5e4fa0ce5753ec5f44b2c2b93d0fda98c03e4fb0d450b47834e41272893d102687a3c1b1e1f6504d8833d41b499c7d840087a05936a5d36e63ec200413529fbd0ba7b26d525f20929071487fc510fab07d05c0829241092086f4868b9b747639887d86858f0750369b07d8f54826a410120e090fb487ebc11321fe9101687ef45cd99fbd840087ff5f7ba1ed904ec837659499b7bd8400820fc2cfe0c81073787e3c1cc60a3d0566b6f741a8a0bef54de838f4145a796166de822643d62e6dd05be82b7c183a09750f3c87f8c150a172b0505ab4d39b7b09a9040185c4c3fd2202d0fde902143dda0c5f0461826d42fc616755fb89b1343e31a9bdc36e8227b937bcf6d50de820fc2cfe09bf048e820f55199a1bdc25e834148ac209910688bd9642cf6097b05bdb2c95f8329de96b1eb7895427a80cd0f3d835ec2ef692f964daa8ee554f22183060387a1c170e0a870494838a4413a1ff10fc4ab2f43d5208990f5887da57c7a6711471e6b2f63d5209a90ff4880b410321fbd0fb487c65827a1eb50586612f7d17a1f37047f823bc12c65d06f45eff0653bd2d63d6f12b42f546120d6ee85ec26a41cc64e4d6c6e8313c15b208910488949842cf6097b05bd879ec1af6177b06038341c3d0e1f870b6382e1c148e0bc705438331d7a7a0ddd6dee835143fde86dd054fbf4543dbe0835736e82b243fd20c8904546f4f764eaf9350b4282a142cf2dbdd06a287fbc1a720939102687b7d127a0a9f10e1833d4df21b93d85488a8cc1622167b0f3d8301cc68d893d84bc835e44819b13d867287d941caee78d06ab684f6123aa01ce09ec22642eea)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x9543049a85b5c13ae08f7057b87f3c185e0a3f071f822fc2d7e1ebf0f74ab88c18ca0a650732825941a1a0e0d0f8f837bc14de9f1d0bc7a3c741c6a0ad929a6b5c75e6860ddd0f3db50b419ce0e1d1b288aa8cc465ae23caa1824d42dae08f70fe7830bc147e0e3f045f85afd57860b5504c68363517069543049a85b5c13ae08f7057b87f3c185e0a3f071f822fc2d7e1ebf478e832b5f0460a6f071a85e3c147aae1d070e85cfc17220a2d071eb6825df067506fc11c34141cc688c34aa185e3c106a0a35066f8217c1a7a95430b9fb1f0c1c3a0d914aa187f3c147e16bf0516b6824159a56cb055385f442ef60def070395c1cf1b61f1ee3e1e550c126a1fcf051f822fc2d7ed8ad26536af0f2a861fcf051f85afd7a868f1d0fd8a550c126a16d704eb823dc3f9e0c2f051f838fc117e16bf0f5fa1b0d4b860a6f05c8b470dae39a5c3caa1824d42dae08f70fe7830bc147e08bf0b5fbdb0c2f1e0d9148e1b470e1bbaae1cc8e1e550c126a16d704eb823dc15ee1fcf0617828fc1c7e08bf0b5f8398cf8f5f6c3caa1824d43f9e0a3f045f85afc1cc66932c361e550c126a16d7047b87f3c147e08bf0b5f838742e7edf430537a0b0c14c20d9163c185e3b05870dd54461a550c2f1e0ad9069e830052a8609d7057b830bc1c7e1ebf0516999edb41208a70b53879ec11f6167b0f83b5e5484f616a8c461c28f52a8609350b6b823dc3f9e0a3f045f85afc1cc6887d7d4177d0f2a8609d70617838fc2d7e) (ReplayFast.packedGroup 2 0x4aa1824d42dae08f70fe7830bc147e08bf0b5fab88c18ca0a650732825941a1aa3235851828f5bf99b0a384d482acd2a8608b50617838fc3d7eae230632829941cca09650686838343e3e0def0537a7c741c3a091d0b9f834fc136217d105b88301c140e0e070f3d835ec2ef60ce76ba187b1c1a8e36515df268c8e1352))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed34Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124)) (b32 : f 32 = true) (b38 : f 38 = false) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 76, 78, 86, 97, 106, 113, 121, 124, 128, 145, 193, 207, 213, 215, 234, 248] := by
    by_contra hno
    have : (neg 32 ||| pos 38 ||| pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| neg 60 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 76 ||| 2 ^ 78 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 234 ||| 2 ^ 248).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h234 : (2 ^ 234 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h76, h78, h86, h97, h106, h113, h121, h124, h128, h145, h193, h207, h213, h215, h234, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

end Packed34Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L1Proof : Packed34Bank.R1.H2 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b32 b38 b39 b43 b48 b53 b56 b60 b62 b64 b72 b96 b103 b106 b107 b117 b124


namespace Packed34Bank.L2Data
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
private theorem check : Replay.Compact.run s0 2 code 0 1 == pos 32 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 32) := by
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
private theorem block (f : Nat → Bool) (h : Valid f (pos 32)) (b32 : f 32 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [64] := by
    by_contra hno
    have : (pos 32).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change (2 ^ 64).testBit k = false
      exact Nat.testBit_two_pow_of_ne (by omega)
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl
  · rw [show 64/2=32 by decide, show 64%2=0 by decide] at ek; simp [b32] at ek

end Packed34Bank.L2Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed34Bank.L2Proof : Packed34Bank.R0.H2 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (31, true, false) (by decide)).mp ⟨i, (coord (q i) 31 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  exact Packed34Bank.L2Data.block (CertH5.Sinz.extAssign p w) result b32


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed34Bank.R0.main (Packed34Bank.R1.main Packed34Bank.L0Proof Packed34Bank.L1Proof) Packed34Bank.L2Proof)
