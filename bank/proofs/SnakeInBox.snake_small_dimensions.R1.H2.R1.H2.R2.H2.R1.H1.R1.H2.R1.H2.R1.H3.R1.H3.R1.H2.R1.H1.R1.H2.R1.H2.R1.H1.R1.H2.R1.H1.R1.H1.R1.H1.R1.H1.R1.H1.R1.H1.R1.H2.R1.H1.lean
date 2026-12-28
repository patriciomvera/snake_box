import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (∀ z ∈ ([(11,true,true),(25,true,true),(15,true,false),(31,false,true),(31,true,true),(55,true,true),(59,true,true),(7,true,true),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(11,true,false),(25,true,true),(15,true,false),(31,false,true),(31,true,true),(55,true,true),(59,true,true),(7,true,true),(41,true,true),(25,false,false),(38,true,true),(44,true,false),(21,true,false),(19,false,true),(38,false,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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

end Packed33Bank.R0

namespace Packed33Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 21441080778755))) (.fork (leaf 12645390409731) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))) (.fork (.fork (leaf 13745036271623) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (leaf 13745036271621) (.fork (leaf 40133315338245) (leaf 22541666164741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 110512261111943) (.fork (leaf 110512261111941) (leaf 110512261177481)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 1155085) (leaf 15944059559941))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 42333143965709)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 95118293049477) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))))) (.fork (.fork (.fork (.fork (leaf 43433863667727) (leaf 96217938911367)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 9346855575561) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 84023517546408279781031942) (leaf 118209782210711)))) (.fork (.fork (leaf 48929945346069) (.fork (leaf 48929945346057) (leaf 48929945329673))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959676955))) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 12550660251)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 1302559))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 88255274378863047984037892) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 125905424130181)) (.fork (leaf 1368103) (.fork (leaf 56628003282983) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 101716168335525) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 103915460059301) (leaf 103915460059277))) (.fork (leaf 130304812884139) (.fork (leaf 130304812884109) (leaf 129361999467265690067828876))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319406406267060242))) (.fork (leaf 33538661834773) (.fork (leaf 64325524299827) (leaf 64324987412501)))))) (.fork (.fork (.fork (.fork (leaf 64325524299813) (leaf 64325524299797)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 1499191))) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65425170161715))))) (.fork (.fork (.fork (leaf 65424633258007) (.fork (leaf 65425170161687) (leaf 65424633159703))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719529) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001528610971)) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))))) (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 8657575999))) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 8657575993)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953559225) (.fork (leaf 12953526449) (leaf 12953526433)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 46734143692805)))) (.fork (.fork (leaf 97926681079912863791333380) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 98531217821732469624815622)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 137221566992417901034094726)))) (.fork (.fork (leaf 1646665) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 1679437)))) (.fork (.fork (leaf 59928551710733) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (leaf 100344827885064449117683724) (.fork (leaf 52232238784583) (leaf 52232238784527))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513))) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 102158438020456222074355730)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206611) (leaf 121510330785941)))))) (.fork (.fork (.fork (.fork (leaf 134705007206549) (leaf 65426781003799)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103367511405016791359471638) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622509769))) (.fork (leaf 123709622493385) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726917660)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98)))))) (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 108203214782563847118569510))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343))) (.fork (leaf 62129454243913) (.fork (leaf 66528037642341) (leaf 62129454227529)))))) (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 128108608430249) (.fork (leaf 128108474212521) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567723))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 148707174052606756505026764))) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))) (.fork (leaf 62129856700463) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 113039213249465437307715638) (leaf 140204310192311)))) (.fork (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8255332459) (leaf 8255332411))) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114816699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))) (.fork (leaf 140204578889967) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))) (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4210967))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4276517) (.fork (leaf 4309285) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4210991) (leaf 4260143))) (.fork (leaf 4292911) (.fork (leaf 4358447) (leaf 4210995))))) (.fork (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685)))) (.fork (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4276535) (.fork (leaf 4358455) (leaf 4260159))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4309317)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4292943) (.fork (leaf 4309327) (leaf 4342095))) (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4227413)))))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4276565)) (.fork (leaf 4325717) (.fork (leaf 4342101) (leaf 4211031)))) (.fork (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4342103))) (.fork (leaf 4243805) (.fork (leaf 4260191) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4211063)) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4325755) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4292989)))) (.fork (.fork (leaf 4325757) (.fork (leaf 4211071) (leaf 4292991))) (.fork (leaf 4325759) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4473223) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4407707) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4407711) (leaf 4489631)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4489643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4424129) (leaf 4489665))) (.fork (leaf 4555201) (.fork (leaf 4407751) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4538825)) (.fork (leaf 4407767) (.fork (leaf 4489693) (leaf 4489695)))) (.fork (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4489709) (.fork (leaf 4456943) (leaf 4489711)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4489725) (leaf 4407807))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 286731))) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 11543085067)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915))) (.fork (leaf 1138747) (.fork (leaf 548875) (leaf 1597451))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 13422362635)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419)))) (.fork (.fork (leaf 1794059) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 11543085075) (leaf 11677319187))) (.fork (leaf 12214255635) (.fork (leaf 483347) (leaf 1531923)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (leaf 1794067) (.fork (leaf 15033171987) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11677319203) (leaf 12214255651))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 1794083))) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 876579))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 11543273516) (leaf 112161729380396))) (.fork (leaf 11543601196) (.fork (leaf 11543666732) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 14698266670)))) (.fork (.fork (leaf 11677818926) (.fork (leaf 11677884462) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 117659958689846))))) (.fork (.fork (.fork (leaf 12214689846) (.fork (leaf 12214755382) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (leaf 13691740236) (.fork (leaf 14362001467) (leaf 1794107)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 942139)))) (.fork (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 14362001475) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))))) (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 13422714952) (leaf 117661435084876)))) (.fork (.fork (leaf 14698512460) (.fork (leaf 13691084876) (leaf 13691150412))) (.fork (leaf 14362173526) (.fork (leaf 14362239062) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))) (.fork (leaf 15033262176) (.fork (leaf 15033327712) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 97) (leaf 1275109379))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 20341569134595))) (.fork (leaf 20341837570051) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 39033266823171))) (.fork (leaf 21441483431939) (.fork (leaf 83022725570691) (leaf 91818818592899)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 22541129293831)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 40134925950981)))) (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 110510650499207) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110510650499205) (leaf 92919001325701))))) (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261243017) (leaf 41233498071043))) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112710479093893))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188135269272494218) (leaf 43432789794823)))) (.fork (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893919480815894662))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 44531361898509))))) (.fork (.fork (.fork (leaf 44531361898505) (leaf 82209907429028706310520840)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 1220629) (.fork (leaf 46731190509573) (leaf 46732801187861)))))) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 86321931657349)) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 122713866717090412655427718) (leaf 119307280507017))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 2080595987) (.fork (leaf 1812094987) (leaf 10537361547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550643867) (leaf 10671579275)) (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 106113677910169) (leaf 106113677893785)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894275589) (.fork (leaf 125905692565637) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 127005875364007) (leaf 127550160291368085226799238))) (.fork (leaf 22542605918217) (.fork (leaf 90068884532267569981440010) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 61027123585039) (leaf 105015105904807))) (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114531869905174670) (.fork (leaf 106114751783085) (leaf 106114751783057))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 131177380490087439629828242)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322663) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 106115288719513) (leaf 106115288604825))) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 138001394393243))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 134804600693310393056346270) (leaf 4362592305)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362543153) (leaf 8657575985))) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559217)))))) (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55530505150469))) (.fork (leaf 117111747322053) (.fork (leaf 136617030286625992707948676) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (leaf 56629748359175) (.fork (leaf 127008023060679) (leaf 127008023044231)))) (.fork (.fork (leaf 137221566956385805480247430) (.fork (leaf 40136939708425) (leaf 128107132035271))) (.fork (leaf 128107132035269) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 51132727140421)) (.fork (leaf 59929625468997) (.fork (leaf 100344827939109294114897932) (leaf 130306155323533)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 61028197523471))))) (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250453817950360633488)))) (.fork (.fork (leaf 140244250521373594172883088) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 121510330785989) (leaf 121510330671253)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 65426915254295) (leaf 122609976631447))) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439))))) (.fork (.fork (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 123709622509721) (leaf 119311441666201))) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 138003407855771)) (.fork (leaf 123709890928845) (.fork (leaf 123709890928797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (.fork (leaf 69825364418591) (leaf 144476007398866557538582686))) (.fork (leaf 144476007398866557538517150) (.fork (leaf 141302345490649) (leaf 141302345490641))))) (.fork (.fork (.fork (leaf 141302345474265) (leaf 141302345474257)) (.fork (leaf 141302345441489) (.fork (leaf 7718396003) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 59930162520101))))) (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 134705544192165) (leaf 1892455)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482279) (leaf 65427854876743))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 135805726941411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 146893563953245979992965286)) (.fork (leaf 62129454243881) (.fork (leaf 62129454227497) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 136904835670185) (.fork (leaf 147498100659037338362216648) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148706731317236538923385004) (leaf 149311194236051052899713198))) (.fork (leaf 70926084202605) (.fork (leaf 111225898279995991999184976) (leaf 138005152948451)))))) (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727329169461)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104664461525))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828))))) (.fork (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 66528440279127) (leaf 69826975031351))) (.fork (leaf 65427854778423) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 140204310323415) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440393785) (.fork (leaf 66528306077753) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980599027) (leaf 16980599019)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747)))) (.fork (.fork (leaf 17114816731) (.fork (leaf 16846315755) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 16846119099) (leaf 139105067245789)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 141304358985975)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 141303956119745) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489))) (.fork (leaf 4243741) (.fork (leaf 4292895) (leaf 4211007)))) (.fork (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4211019))) (.fork (leaf 4243787) (.fork (leaf 4292939) (leaf 4309323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 4211039)) (.fork (leaf 4227429) (.fork (leaf 4260223) (leaf 4407687)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))) (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))))) (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4440475) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4456863))) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))))) (.fork (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))) (.fork (leaf 4407723) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4456887) (leaf 4424125))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440509) (leaf 4489661)) (.fork (leaf 4555197) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (.fork (leaf 4522431) (leaf 4456897))) (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4456905) (leaf 4506057)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))))) (.fork (.fork (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4456919) (.fork (leaf 4424157) (leaf 4440541))))) (.fork (.fork (.fork (leaf 4522461) (.fork (leaf 4538845) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4522463) (leaf 4522465)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4407783) (leaf 4424169))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4506093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4522485)))) (.fork (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4440571) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 1335435) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12214951990) (.fork (leaf 1532043) (leaf 1597579)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 14362435670) (leaf 1794187))) (.fork (leaf 1925259) (.fork (leaf 1990795) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (.fork (leaf 1335443) (leaf 11543928876))) (.fork (leaf 11678146606) (.fork (leaf 1532051) (leaf 13422977096)))) (.fork (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794195))) (.fork (leaf 15033589856) (.fork (leaf 1925267) (leaf 1990803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 117657945423896) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11544059948))) (.fork (leaf 11678277678) (.fork (leaf 12215148598) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 15033720928)) (.fork (leaf 1925283) (.fork (leaf 1990819) (leaf 95669054717996)))) (.fork (.fork (leaf 100067101294636) (.fork (leaf 12550766636) (leaf 13087637548))) (.fork (leaf 109962706092076) (.fork (leaf 117659287601196) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (.fork (leaf 15771992108) (leaf 16308863020))) (.fork (leaf 100067235512366) (.fork (leaf 109962840309806) (leaf 117659421818926)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 15772008494) (leaf 16308879406))) (.fork (leaf 12214296630) (.fork (leaf 109963377180726) (leaf 14698332214))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 15772074038)) (.fork (leaf 16308944950) (.fork (leaf 14362828886) (leaf 15033917536)))) (.fork (.fork (leaf 1925307) (.fork (leaf 1990843) (leaf 14362894422))) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 16309092424) (.fork (leaf 123158993305676) (leaf 15772254284)))) (.fork (.fork (leaf 16309125196) (.fork (leaf 14698594390) (leaf 123159664394326))) (.fork (leaf 15772336214) (.fork (leaf 16309207126) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 15772418144) (leaf 16309289056)) (.fork (leaf 38656098346) (.fork (leaf 39193231434) (leaf 39327498320)))) (.fork (.fork (leaf 39595999320) (.fork (leaf 40401535092) (leaf 40535769206))) (.fork (leaf 5538369) (.fork (leaf 5620389) (leaf 5702319))))) (.fork (.fork (.fork (leaf 5784249) (.fork (leaf 48189956681) (leaf 48995361355))) (.fork (leaf 6062811) (.fork (leaf 50471936591) (leaf 6243057)))) (.fork (.fork (leaf 6324987) (.fork (leaf 6406917) (leaf 6488847))) (.fork (leaf 6570777) (.fork (leaf 54633194075) (leaf 6677085))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 3 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 38 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨extraU1, (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 14 (by decide)), ⟨(sz.holeEC 20 (by decide)), (sz.holeEC 21 (by decide))⟩⟩, ⟨(sz.scStep1C 7 (by decide)), ⟨(sz.scPropC 8 0 (by decide)), (sz.scPropC 9 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 10 0 (by decide)), ⟨(sz.scIncC 11 1 (by decide)), (sz.scIncC 12 2 (by decide))⟩⟩, ⟨(sz.scPropC 13 2 (by decide)), ⟨(sz.scIncC 14 3 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scPropC 17 3 (by decide)), (sz.scPropC 18 3 (by decide))⟩⟩, ⟨(sz.scPropC 19 3 (by decide)), ⟨(sz.scIncC 20 4 (by decide)), (sz.scCapC 21 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x2e900e943b481b4b02d20cd28269601a41ea507520352c3548154a02a5c3948194a04a408a5802907c941e4b03920d9282c9406483a4a0d25e0524092500920f12c1c480c4a1a25828900894384a0c2404250412e00241fc507e203e2c3788178a03c58771037140b8a19c409c500e2f87b103b140d88358b05620162873160cc404c504620062c3e881e8a0745c3688168a03441d45835101514128b00a20f22839140c88348a0a45e02441c4506220222c1088008a1f8583e101e14370a0b8403850ec2e0d84058504c200c2c3d081d0a068586a102a14050a1c840c850242fc1108010a1f040f0581c106c14160b01820e82834101416090401050f02e0e0406050d020502c0408380a0c05810102014000a1ff80ff903fcf0dfc05fc80fe077e60df805f90cfcc13f003f21ef9077c037c86be7057c017c873e033e604f808f9007cc3ef01ef207790dbc05bc80de7c3af01af205780979805e079e41cf3033c0d3c829e009e61c780c79023ce087800790fdc07dcc0f7037720bb980ee076e41b7205b819b904dcf00dc0f5c83ae01ae61ab80ab9015cc3970197204b9045c005c87ce7079c039c86ce02ce603381d39069cc0a70127201390f1c071c818e7f0d1c051c808e070e60c380439041cc00703fb20fd807d986f602f6407b38776037640bb033b304ec00ec87b660ed806d90d6c82b600b6439b3c19b009b208d800d987d603d640eb30dac05ac80d643ab01ab20559c12b002b21e580e5981960696414b3012c0e2c8316408b010b20059f0fcc07cc81e606e660b9803990eccc1b300b3219980999806607a641d3381a606a64153005330e4c064c81266089800990f8c83c601c643633c163006321d180d1981460246402330f0c070c81864343014320219c3830183204180819800607fa41fd303f40df482fa407d03bd20de9f817a067a413d003d30f74077481ba61ae80ae901740e74c19d009d208e9c01d03ed20f68076986da02da406d30eb406b4815a412d002d21e69e0e6806690d340534c04d038d20c69811a021a400d21fa80fa903d4e1ba80ba901d40ed4c1b500b5219a9826a006a43d520ea806a90d54f82aa00aa43950195302540454802a61f280f2903940d94c165006521d29c1a500a5209280129878a038a40c530d140514808a4385018520429e082800290fe407e4c0f9037920bc980f2077241b9205c819c904e4e01c81ec907640364c3590159202c9873203324099208c800c90fa4ff07a403a486d202d2603481d4906a4c0a90129201481e4983920192434938292009243890189302240424801261f880f8903c486e202e240713c3b101b1205880989806207a241d1303440d4482a24051039120c89c0910111200881f0983c201c24361305840184874241a100a120909f00840f048382018261a080a090104c3810181204080809800207fc41fe381fc06fc417e007e30ef806f8817c619f009f100f887bc03bc40de3c35e015e202f01cf1833c013c411e300780fb883dc40ee036e20b71c06e03ae20d700571825c005c43ce307380338869c414e004e21c71f831c011c410e000e30fd807d881ec61bb00bb101d80ed8c1b600b6219b1c136003621eb00eb181ac06ac4156301580e58832c40960116200b1e1f300f3103980d98c166006621d31834c014c4126201301e310718e06301a3105180118c386018620431820c000c43fa20fd007d10de8f82f400f443ba01ba302e80ce88274601d01ed107680368c35a015a202d1c39a019a204d008d1803407d441ea303a80da882d4406a03aa20d51e0550095100a80f28c1ca00ca21a5182940094438a20c5004510428e00501f9107c803c8c3720172203918764036440b221990099100c8fe1e900e9103480d48c152005221c91832401244112001230f88078881c470d88058880c4074460d1005110488c02203c220e1103080d0882847808407044182008230408000887f860fe007e10df082f800f843bc383780178433c013c300f00f7083b8606e01ae1057080b80738419c3e04e008e100700fb0c1ec00ec21b6182d800d843ac01ac302b004b0805870f3007308198069860a6002610e30c18c008c2086100300fd083e8781e806e84174007430ed006d08168619a009a100d087a803a840d4386a802a8405403943065002508228600a01f21079081c806c841643f01900e90834801486092001210f10c1c400c421a200a21808807084184381080208400403f8307e003e086f060bc003c10ee08370017043383c138003821ec00ec181b006b04158301600e60833040980118200c1c3e801e8207401b4182d000d043a8306a002a08250402803c820e41f03200d208290009061c400c410220c108000821f800f8181e006e04170380e0076041b000b0304c000c087a060e8006810d4082a000a043903c190009020880008187c003c040e030d80058080c043a001a020501c120002021e000e01818006804140301000e0083004080010020001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe5d0fc2842242fe20ef104f8864541be20bb106d887b9417121f15078983bec13f60dfb07b982bcc13e6040702438386c3c111f1584ce82e8c087a1fc50bbc85294162519158200837c41c820be107f087ca414c60493078983bec1bf60f7304f98101c1af60a5306c183b0c14451ee5820083c04156217448972c3e1c0a8e044705a38105c1f2e1f808bb2c37c4133a1b25091282e8c0a7a10890f3487f1413e20b13021885d14174a04c90758826c4294a0ac30511839ec1af60f7304f9810ac1b560b2b058c86ca2294b049305298278c140e0af3057d46c96133a043d078983fec1fe60f8b0298827c22c4b0be505d285d12244b04010789867141ff60bc10c2247f161df60dfb07b9827cc080e0d7b0e94467161e260b3d04fd82bcc17751ac586f88124c14120ba5022886ca414a51f45885883dea2e8b0df10b6482c22268b0db50ac883c8a2a8b0af305cd465161d860bd888a2c3bec39611e45824982b0c324215610529471161ee60e7a8a22c3fec308b0ff307c5827c23f0b040106f883e0413a20dd1070483a3c171e12188f42c792413e11685820083f041b8209f108e882b42310b099d071e828f42e0b0f130d82c6f441e451305877d826341e2515058200837c426620db505f082a6c1d36099b0579827cc1be60a0b058582e2c15a209f106c482704162111f98589825f41df60f7307dd44be61b6214f88e7cc278c162514f985d88278a31f304bb087cc3dcc1d151f7984c482c222ef30fa505618288c16f60df30cbcc146c17c911798249812ac13560f7306f9839ec0a0e17708c3cc124c15a60f1307cc83bec1ee604aa8edcc3dcc2b7304ab07cc466e608c60a5288dcc3ffc13b60b3b053682e322573049305038389414a518b982498112c16960f7307f9839ec1df60b07051183c4c3c730ac305698294a34730a230de883c4a38730eb10584450e614a60463027c440e61be20a4b0becc28c416111bd987d18294a27b30df105d283d9416120f8905e947b6631b20efb07b9836ac1fb20969092c46366133a0493058983c4c1cfa0b6307ec836ac17560f73057986064140e1888892cc124c1df609fb06fd83dcc15e609f306d5829ac080e0dcb05b5835ec08720a2307d283d941d4a0a5307dc83d4c17520f788b8cc3acc14a51b19824982dcc1de60f7304f983bec30320e070944468661ee60b72890cc652415e11c19872082ac41611181984ce839ec1df60a230df4c3ef4162513e98249839ec1af60f7304f98101c1bf60a5305b182c4a39d304c9021c453a609260b73077983dcc13e60e7b077d8381c144619698589838cc14a51e698249866a41ee60407052983bc41b160f8b04f983fcc1af60ffb0511838cc162519a9874583bc223530b4b0f54c294c1fe60b068d54c3bc413e20e31058482ac421530b31072047ca61f4a0ac30c9446ca63c0204e30574474a6133a10f10249464a6133a043906d582eac1ee60af3073d83bec15760a230fe4c3c4c2f93043d05ee46f261f4a0ac30511810e41cf611c987b9836aa3d930a07052945b26133a049302258392c16960f7304f983fcc1cf60efb075d82c1c29e11549826485a823293108907a18792609260e8b06c583e2c1ee609f307f98101c1af60ffb0d4446e260926044b05a583dcc1fe60e7b077d82c1c35130a230944c2c4c1e260b630c44c3d4c14a5108984ce83a2c2062099d07c584dc41fe6043d07fd83c4a3c130df1024982e241f120be507d28294c174611108ff8c38c413e117f184ce8124c16e60ef305f983dcc13e60ff3073d83bec1c0e0dbb0a78c3c4c17ba10f1821e82e8c2ee30a230db8c2b0c14a5137184ce8124c1d160d8b07c583dcc13e60ff3025d8101c1af60ffb05ee8288c1e260ac309d8c2e8c14a51db184f983aea2b630d9d055e852c22363040107d0839841c811ab189e8835ea25630bdd0e58c298c1e2514b184de810ca31630fa305e9442c61fe6048a8f98c367417320b7d024c44cc6091a0f610ee885b441b691131825d82f723c630e0b024583dcc1fe604bb020383dec2741103185ee87f461ee604ba8be8c288c37a3169106fd44f4613e60d8a8ee8c3d84091a04d08ce8c2bcc143511d18d688362a3da30df3079545b461d361ad184f982c2a25a310d104fd473461ee60efa8a68c3bec1ee60eea8868c2bcc13b51f51854983f1c1c4e044707638359c082e0a57074a83a74153a096d0f084714617e204290b0883a5412da0f67074e83b1c0a2d1d9184da856461af609f3074d4464617ba0b83079145a4613e60d7a8d48c2fc41526042705b38385c1f2e1be1074482a740852041d074a83f4c0aa5111186c182f4a3c230db302a94584617e20a93020e810a40aa60e9505cb8111c1acd17e1820e8154a37c30e1707cb858041d3915e182008390423c30f21026847b861d4a0f85078246b861be2049305298101c160e0f7307f9811ec169604430eb0c144416111561875d827cc1c0d116184ce8124c16e610610a1044986133a0493022587b0420c30f73024182a0c36011ba187d282f62274311810d504768608021a0106f846686080204610a4047a8608860f228b50c3e6408711aa184ce8124c3e420a830c908560414a51f2184ce8124c1c460b2302418548614e60a528c90c267409260a830f20458860802099d025482aa41bb1142184ce8124c16e60ef305f983dcc13e60ff3073d8381c1b7613408f60c26740926044b072582d2c1ee609f307f9839ec1d760b0709a0c460414a60a730ac082c8c3c830f4305ee4590617e20e29029483a2238830df10bc08124a30830d9102684410614220ad08fc0c58041539178187c982c2237030df102498382414a5158185398360c1e451181823982b0c16451681876183e441fe91281873d83dcc14b5148184b08390231030f73021d442061ee60efb058945c060a060d988d80c39ec1c45130182a28380c16311501871282e1417c9110187d28780615860a388b00c480415251a018a00839022403097306b98154a28030ef304f98392c1611) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdfb0791827cc13a61e1b870d82f922c370df1027283b241e261eab04fd837ec1e460af304f983e0c14160b0b058883d4223d70e450231838941ef11aeb852982b0c37411ceb824982f942b160bd88875c2edc1d1e1a9306bd861ac13e60961026a83a6c1b691e6b86bd87aac13e60f630ac9471ae1f7a0bdc8a35c6cac0801186b8200839ec1af60f7b07b9827cc1fe60b73074d8122c24551eab8249839ec1af60f7304f98101c1bf61acc8855c2ea41df11f2b85298560426151b2b877d837ec17f60f7304f9837cc16e60b0b04cd848ae1c8219a108f0826d230570445077182c4a3f970a9d074a8145c1d8e0f668ee5c3b8c1d9915cb86ce83ed41afa0e748f65c37c409260efb06fd83dcc13e6044b0255836ac080e0e1b058483e642a020d91052982b0c0871164b875e8290a34970bf105498151c25ca0b4705f68109c1f2e1be10cc983a223b171f9302004562e1586052505294462e1be20493056286a2e1ce60be48945c10041be20b7302258422e2ba60e408f85c3ac4134a05048d85c123409bd130b85a182f723a1709c105b84542e08020df10820836241c820db105b84482e1c0e16528e05c382c1e160f7306f98101c0a36165305f244fce08020e410274867ce09e60af3051547bce08920be48b79c100409760dbb07b983fcc1c160bf30568838441c811b7385b983bcc17e60f7304f983fcc1cf60e0706dd8594c23211c7384ce8382c23a60f7305c1844c22f671ed1058c46ece08960b0889d9c2dcc1ee619a88ad9c3a2417da199288d9c39c41e091eb385d8836c41fdd1ab38aa98372225670ef104f8826c428a518b386f8812ec1d760f7304f983a2c1c9612328a99c3fcc1b760bdc8899c26740926048305418148a24670b0904d883bc228670f2b0e2983bc220670991072047f4e147a047d05ee46f4e133a040305fe82f722ba70a9105844674e1d860e6e88e9c382c09160f7307f98101c1ef611528a69c28041b3a09a906d4812622ea7049b07b98112a26a70b9102684754e1ee60e0a8aa9c2bcc1595195385c882c2222a7165307914794e168e0f968b29c124c08e615208929c2ac41c811c5386f982e2a28a70bb105988768220a70435072047e4e1ac20a610e6686c641c811d9385f68154a2b270dfb05894664e16da055288c9c376c13e60f9a8b49c71141e451a9384ce8124c09060a8305114624e1ff60ff307c547c4e1e2e0fdc8b89c76441e451b1387b983a2c13e11d1385cc87cc416060fdc8889c62041df51e1385068110a2c27050307ee4684e133a04930cd18598c31c614a3054183a0c1f3a055d051187a0c1cf60d7b07b9827cc1b160ef104f8810c42af918e38200837c417c20fe105db838041e021d55096e83d0c2fa218d88b31c10041be2099d02498120c29460be107f0838041e021d55096e83d0c3db119a38200826741b2a0b010740829741eba162c8a51c100432920ef104f88608c08621d550f4183d0c36320e41025082c843faa0f7306d5856e41fb118238e618770c37861b7d0adc46f0e30f2117907cc4770e35860f99025583dcc1df60d79078946b0e365a1db909a14730e260616430d9684d0c1ee6157d06c185a0a26870493020d83bec17ca0f1307d2862222c87040104ce8124c13a6168307b983bec1e26043d0f2282cc43d061b190c6c8460e16420e408f41c46f43999168386f8826740926044b0203855f416120a5305ce813243e5113038200837c4133a12fd0c5c82c24156204c90758826c4379215fd07b982dcc2afa0e4105ce83f042ec915fd824983bec30320b13078982b4c294912fd824986cb42ef20a530e3e82e8c2afa1b7d87b98106c303216248abec37c408960dab025d82c2432420ba50e74471f61e260efb04fd837ec1ee60af304f98112c090e0e1b09ec82f92237b040104ce8124c15020e810d1e8120c15060d930511839ec1af60f7304f9813ec1b160dfb077884be416251a3d82008267417ba1949025d82aec1de20f7305798128417620db1059083bec17560afb0880873e225bb040104ce866741b2a195d0e66812a415520b2f0cf68407420b9195d8200826741b020bb705ee86524097609f107b984c1220bb040104ce8733409520aa905978427433d9199d8200826742c5a04a905548135c165e19ed080e84276243a0fa50a8e83dcc1d161d1d8518827c22a3b049302038294c08c60f13071885112243b0be5020d83dcc1b561944880ec37c409260f6505c48149413e219ad0745467b61be21d6d078983bec1ff60f7307f98112c1b560f8b058483bc4174a04c906ec475b61be204930ed6827c41d160d8b07b9827cc08960dab02038386c16120ba505ec878e417c91dad87d1835e4355919ad87b9836ac080e1b7105ec46ab609261b2d052983e9415860be505ec8472408351b2d86f88101c160e0f7307f98106c1696168c8b16c10041be2099d024984b3417020be107f082edc17ba1f29025d83aec1ee609f3077d8381c359b1bd9078944b36329a1ccd82008267409260e4105b985fc41ee604830541839ec1445194d82008267409260455071f861d43d1a0fa30fea83dcc080e0a5307d285634144a0be48ac6c386c13e60d8b0ff847a361f46128c8b46c2c24174a0be48946c37c409261e0d05298101c160e0f7307f983a2c1df60b4b0778870d416251e0d87d282b0c21ea144504f882c4c1d160d8b05c58138c1ee609f306f9810ac09560dab070d83cac17ca0f9905ec82ba412f20b18887ac6dd41ee6041b081a46dd61be2044b0255836ac16120df106bc82f941c3609f306c5855241de1187586f88124c1e260efb04fd837ec1ff6144507b982bcc13e60ff30225812ac1b56040704ed8386c1f160ef1071882c24174a04c905f2868d414a60ac30b50468d609260dd306c6470d616120eb104d885292206b0d7905f247f561d161ff08beac37c41af60f7b04f983fcc1b16048b04f88362415a11ad58200845841c811cd5820082674172a0f95076183e441646128105fa47556133a0b9d07ce8117414ba) (ReplayFast.packedGroup 6 0xf130de8856026d83099d02038381c1ee609f3073d83bec1d761fc9079149306168604c31ca08294a6183099d06da87f4c13692f4185ee8150c14a52741877d837ec56830f7304f9812ec080e0d7b14204d50616860b2292a0c13a41509394184ce8101c1c0e0f7304f9839ec1d7611909320c2fc41b3a0bc3020e83f24390e0459083d4d10617ba054305914e1062ca6284185918c106133a0493026187caa5f03280105914de06133a0493055183a8c0a260e730d824f60613e60eaa96c0c2d1c154e14d292c0c3c8c16460b8309854c60608020e25023183c4c1c260e0307fe83b8c1f7211eb1e40c13e417820ba89a40cfc0413392481827183ac41c2604f1073c83c127e030ffd06fe82f726e03040107988113413e20af9076082ea27a030df1024982f947c020a5306d2811941f721f069f00c118c23d60e1307fc83ee2740304010a2283bc42e76053109294b006094a13869a00c3dcc080e380182618294a5003099d024987bfc14a60407070383dcc13e60efb075d871ac16251eff84ce8124c0a860e3305ee879fc162518ff823483f7221ff0493025d8101c2cad1b7f8200837c413a20bd1027c465fe1e26109b027c479fe39a204ba8b3fc118c1df11a7f84ce83e2c3c920ff307de83fec16251fbf84ce8124c1d160d8b07c583dcc13e60ff3025d835ec1ff612570589472fe0802099d0d7b8747c146e0ff7071f83a0414ba0f5d0f1f83d1413dd1e3f8b4f8677c1e260efb06fd83dcc13e6042b070d8386409d20ea505f2828943d9519df870c8124c08c61b9f07528697c16260efb04fd837ec1ee60af304f98101c14f60d7b052982b0c23021e1305114697e092604e307028294c080e0f7307458106c321d1b9f8249813a43c1e0a2b058982bcc09c61ec88b4fc124c15720eb902748783c14560f13058982bcc09c60a070cdc4747e133a0963078983bec13f60dfb07fd83dcc15e609f307f982dcc085604ab0535812ec080e098705dd829ec1c360d7b07c5863bc0aba18af0d49463be3f5e1c6f07dc84dbc3cae156e89b7c2ae41d721ff68ab7c1004269e1ff70a4d814c4294605210720471be08020df104e88374409e11faf84ce8433c255e0b9d053e826e414460b230f09854041bf2169a8957c267417ba1f2f0c57c2ae41d721e0e8f97c100409260e190ae78783c16d21ccd07528528c1d820ac1059e813c41b060f9907028294c3e520ac308c083bd41d6515cf8200837c409260be107f083c0409d21f2907528633e2a020a528867c10041be209d105e88526a269f1e8f02008593c0a4204a10a1982c622c9f04010dc783dcc0a56130106b08762c1c8219f3077446e3e08020b730215839041dd20d610d0947a3e0802099d073e86c641ad20b13072082fec1ac217b28b87c3fb42b651b0f84ce8124c097604070ea34643e17ca0d7902784783e08020efb07fd83dcc1fe6042b07c587bdc09d11ff7820083bec1ff60f7307f9810ac1f160f690f7bc148409420ef08d7bc10041be21577022082f441d1e169b07a283bdc248e10d70dc0455de08020df109cb82e04176e04090f2b8435c3f6e046307128619a3f6f049305298138c248e0da5058983bec13f60dfb07b982bcc13e60eeb026d812ec130e0b6b04ed82cec1c360d7b054283ec41d1a099d0a6b8575c39ae0be5023c85f5c17060a3d08dc45f5e1ffe0f230786829b41f1915d784ce82f740a8611f9075982bd416461cd7877286e9a29af0a7904dc82f9221af099d02038381c1ee609f3077d83aec1e26184705894795e1e8a0dd68b2bc651c14a51a578ba38100224af0e3305b185f241445185784ce8124c1ea60ba30e358288a272f0f450eed8689c1be21ca70c8b829e408f20a25078982c241df60ffb07b983fcc14d60f8b07dc83ac409e1191786f88639c33ce04e30cd38369416260f7304fd83bac15e60a8505b583ac416120a310b634679e13de0fb90535825ac1ee60df3077d826ec328d18e782498799c1f720a6b073583dcc13e60efb0703866e41e251e6782498669c1ee6040705298118c30cf0f1304fd82bcc16d61ba7879883be2274f0a9305cb8155c3eb519a7874583bec1e260b13073c8101409e11ca782498112c1c960b4b07b9827cc1fe60efb073582c1c1e260b1307dc8118c27351a2784ce8124c09060a83020f86f1c398e04050ee346f1e1dca0a790d1c4771e1e6204f104c582bcc16d616c784b183be2358f1a4b07f684b92398f0b1306fd827cc1af609b90d4945d1e08620e490260827c23a8f13b105ee4551e23620ef08ca3c26741e260b13073182d8c17b9124786d28138c2102105a8c23c398c15c60bdc8fc3c1004133a0ea90eed44e1e16da04328ec3c3c9c0931158789dd852ec1c9d118784e1814e23d0f0df1022583bac3e160b088e43c2a4c16ce0f970dad83a523e0f17d905bc45c1e0aa60b65074a44c1e09261b7b07b98101c14a614fb05f28386c0a3609f306f9837ec16f612ba8ffdc124c08960b4b07b983fcc1cf60efb0583865a4164516fb89ad8124a35f7049304e982b4c2e0914fb824982ccc09660b130de882c8a36f70df1024983a2c08360e7b077d83bc417ca0b23058982b24140a0e330c9d441ee16720e39027e8370a37770f49058444eee154a0e65082d8153a33770bf10fa883a2412ca1c510fe544aee16260e330591452ee09260dab020386baa3e771c45059145cee1be20efb0a2283dcc14621bb28c9dc124c14a60407050383dcc15e6041b07f58299417c9103b87b987f6e1c1604d08bedc3674154e0f170e894776e12c60f310a4d4676e0926044b05a583dcc1fe60efb058383c4c16260fa30bad47d6e176605528badc3d8c14a51b5b87928154a26b70e7b077d83c8c1ea60f1288adc39ec1e451e5b87cb8664c37c11a5b85a483a5224b70f23078982c4c1c661888882dc124c1dd60407058284e6e09c60a528ecdc2fc415260b4902528764c1e39169b8231847ac21360f128e4dc586c2e35149b878982be4213709fb0f8dc2bcc16d5171b824983c4c3d56))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e1057082d025e330b9102688754c48913b199d34837c256332e61059283a22463324090d484f4661be234691a8cc37c409260e0b028583c2c1ee60af306f98296c080e0b9b028d8594c7fd20b09028883dd41492046d05f28294c156636109ff4c37c409260b911224837d41f0609c905ba8374c17c92de987c883b0c17e925e98200837c409a20ad107088144421152ee9979881464163204010778827c409420bc107204b3a60802099d1274c3ca43f0d38e982008267452d20d9505ca8387c1b6a049b07b98101c2ca609b912b44f5a609260f83026982dd24ad304931dd485c4a52d333a906bb82d3c1372286906f88594c74d30407058383dcc1fe60e0b05a58d1a615a204d102888654a50d305550249836d4268a049b1c1083e0c68013ba99ad08e08257531a19073d4cea6445209f704dc8d6a25b530bb906d74d6a671520b8305aa8baa433420e730b4982dca5d53040106da8126c1d360f7304f982dcc16162ca98568813441c2210329c54c2674465219a105b982fcc1ee60ff3073d836ec17ba0e731aa048ca61c8a0e7313c48d4a6133a049b074d8266c1ee609f306f9812ec1af60bfb05ee86fa4164532298f29858024453040106f88d72413a20fd116b84e0a614023c0906ce4c0a617860e39059c82fa41b8537c98778827c408020df10518814c438313dc98744825944c8135c98200826e4769219a115648e52451920db504da83d5475930f2107204ab262ca6040707b98382c09360ad104da838442bc128c99244813426193040106da826d41b8210529ba4cc7841b0639209da4ce4841f06049307798df84744209f302a18d4827293099d02498126c1d36382107b9827cc0976040706bd83c8c17060f8317a04b1261fea344984f68294a48930493052d8101c14a609ed026183fd25f130bad07ba4de265cc20e8893c4c15541b693b898200837c41b020b8106f082f840a1209b915844e62613e60d7b1ca84c6261b3a21710581836f41ce9368987058122c1ee60ff3025d8101c1ef628409644c3e0c65e20a529244c382c1616048b08e983dcc13e60ff3025d83a6c1ef625209584c3d441c16048b07b983fcc0976040707bd8e10252130f7302038594a42132db1054e4f826176210a89704c37c4089604cb05848a8261d620dc89904cad441b312209879882be278130de905f48b54268130eb10778490263cb60a929c04c36c409d128099bb882594390d20098225893c41ee60b8308ad49fc608020df104ce82e541f2a0ff7026182c8c1cf60f7302258296c161209ed04fa4bbc608020a851cf082a440a4204d09978c122c38e60ff302a183dec164524f184ce8112c1c960f7304f9839ec1d7634409bb8c2fc415260427070b83e5c1d121993078e4b5c61372050d14b8495c61d860f91051c4a5c61ce6331098b8c2ee409ed21718500836740a8e0aa7077383c5c1fba15cb0281829d40a6a0efd05a0810841331287187b88fec440e30de51cd84fec61d160d8b05c583dcc13e60df3025d835ec13362ee096d8c2fc469620a9292d8c14d4168139b18b298101c21f21c6e90d8c2fc415260b17078b8111c168e0417021383e5c37c20a9d1a58c35b412da17e107444a2c63fe212b29858c3cc41ee60e8b02784bcc608020a6106b0839027663040104ce839cc1bfa0ffd05a2814b474620b95022a8377c13de096307d883b8c71220e129d18c1004133a2fd11fe883aa4085e054f04b183ec41dc60e130a68896827fa32dd104ce4bf4612fe041f04b183cc41f620ee307098624c09e12dd185ee812ec15760dbb07b982bcc1fe60e8b077d827ac17e6040106f88e3447ea20dd105e883bdc534205049c68c2adc1bae096307718384a7ea3040108d88551c13e21eb308544ad4614020d9d020c83fa45aa32fa107ee4d5461fe60bf308d84e5461e460b2307c18858242a3040104ce8124c1b2a0b95070f838fc09be04b51c108126c1d36099b07b9827cc1be6040706bd82fec24b53791932083c724f2304011e4083de257230d9d055383c5c2fb63d110c7f4d646179a1e6a92c8c111c274d39918200826741b2a045506ef8258c179a3d609348c1004133a0b95022a8377c13de0bcd0771860ac7123111307664a2461f060bd29848c25944c820e95138883c726e230e73118849c467b420a929d88cef841fb92b118cd084d4a66230e451f5048c4639aa0d6e9e88c2fa42e012d1184ce8124c15460ea305094a4461be2049305628271412c604f89b08c1004133a049305ca83e541c3e0e3f025f8e00413e9241186ce856c408ea04bd079e8b0027fc30a2d05df4bf86145a0dbe9bf0c6dcc133927e185c886aca77c30a0107a383a9c16820a1906cc4b786133a04dd0875836fa73c30e2b06f58950263c3049307798d08474412ee1929083c8a6dc30bf106ce82f0c16da05491c708592c09b12ce18791813d42a8a097a9c70c2fc415260b6d02a48154c15b20d65052c49d864782046307318a98266c30dfb04f98786a7ac30f130968811326ac30df1024982b14138a09630cbf48586498204929f30c2c0c2c252e6185498385c1f2e17e1078e4a9864f822da09930c2fb41e392261854982d9c1f2e17069a30c119448c309ed07594e1861fda09cd02a683c7240c30b0904d2854025f430a6905a04de8615260b67070b83e5c1d2a1e11078e4f6861fa60f6c96d0cc684092535a182618f4824b430e85027281212534304e50e374c6865a420e9311904fa86092622a1169083a4c46422741073183c4a4543099d024982e744f82372107a983b4c1e2609fb05798276c1f1937218791835ec13e60dfb023183c4a46433bc104ce4f4861f060a529690cdb047b81352187038294a4a4330c105914e48616e60ef307b9827cc1cf6120b07914d8861c0e0dbb18204e88616e60ef307b9827cc1cf60e071be04d08613e60e071c004e08609360e9b07b9827cc080e0d7b1be0c594c164527c189f48be0277830bdd140087cec097523c193a083c4a7b83099d02498294c2df60f73025d86c3c17ba) (ReplayFast.packedGroup 6 0x44b07b983bec228a0b1305ee83ef437112e0d8200837c41b12043108c182d42641b049312f48b22423a52c0d8200837c41c160e8b05688134413e20ef106c482704164204c90ed04afd61d160d8b07b9827cc08960b0b12f4497d614020d9d052a839541f6a0ade9f7ac36e416dd2ef585bb8133c095e09af04dc82d1479e922f587398b3d279eb0e731a7a4b3d66f6a11b09a7acded423623e349c7ac3cc46ac128f5873a829d46eea042106de888926eeb0a0119ba83a6413420b4099bac367452ea0e75053a83a641faa0efd07ee4a5d67cc20d9c98bac26740926048305418114c1ce633349d3ac2fc41d2a1d9b074483fb414512c7585c5827c268eb0f050250813a270eb0547143ac2a9c1e2e0d991c1482e625f6b0b25026c4ded6676a099d05f986c642a6533b584ce82dcc17e60f7307f9839ec1df60dbb058983c4c30ae043d0a744dad657520e22935ac3fec25613ab584d0829d2556b0a0d1ca84cad616621445105a826741e260a6307d182f7450021e84905ac6c4c09753f3585868e3a25e6b0e0d021a826d24e6b0b7307b983a2c516133358200837c414460e7b06bd83dcc13e60b7302258362c35513e3582498bf545aca0f130ca38118c14a610ff070382c1c1ee609f307f983a2c1de60b4b1be44ff561dc20a9e97eac3bec1ff60f7307f982dcc1f163a0091eac37c409260efb04fd837ec1ff60f730579827cc1fe6044b07758121c1c360f8b1faa8294c1b4a04e305f28289416120eb10278811e41e093f5586f88118c1c4a0f8305e9811b440c133559dc4814b458aa0ffb07f983e2c38de385494aac2fc415260427070b85904155a0ead028e4e9560a5a2ee8952ac45843c62126108d88bc5258ab0f1307d18298c54c13855877d837ec472a0f7304f982cc41c620b73058584a2c236204d091cac3bec288a2d9587b982dcc2361259585f882a4c452a0aad07568ea5447ca0b1d058a8b452752b0a95028a8b4540a3922959a4a81454402a16409a4ac3674622a211505a38140c16061f129f8ac2a346a292f1586f88134430820e9105848e394208234810d6a4b456420a0e169a8aca694622a0b47077389392622b0f97180a4845650ca29a50b0082e5c1f2e044705a382b9c1e2e2e249e0ac3ed415ce0ee7022382d1c172e30158b0088212402b0fc71a328109a5fcb0e0b0f1889f961ee604bb1a404af961c963ce5093048f9617e20a93055683ab41c5e0f7f057f811fc1e3a0a8d020b8385c088e0b4707c382c5c1dce31249e72c76c469012ce585c8826443b4124e5878b8c49271cb040106f883aec1b7609f307f98392c17e60b0908208390266cb0b090588813243a152d65825d83aec1b760f7304f983fcc1d160e4b05f98df226ccb040113d28267274cb175b07094a996162a3265824a85804172e0f971a32c111c168e0ae717024a196151a21b110428a694168e0ee7171249e961b2a0b9507ca8115416020e8107ae890926b4b1f1b04c54969623060b709cd2ca094534b0547097282d1c084e0f9716d886f824d4b0df102498bc64664a27f1026182c8c1cf60b7b07bd83dcc1be60ff3052d8146c091609f5056882acc3de5332582498294c080e0f730705839ec15a21ae107914c4961b3a28251f308b89614020d9d073a829d41daa09d51112c96c41fb93c2582168377a584b09f306c34d0961f6226909212cc0947f893825918283b7a504b209905004c0964e0a0db906b74ff161be2049315c28de1412ea20450546839cc168a270506b78d5141cf6097b06bd82dec1ef60f730579827cc1be60ff305458101c14160b6b06c58146c09160ad1026882c44172217d5022483624085a0be505b8811c417f20da50a1c4d5161e460b230261814b4708a224504c4838c433761445021283c4c1f4613069122c37c409260b09178c83d4c39353845822587fec1ee616fa9022cf61409bd3f8585a282cb42a0937859b0283b7a4f0b0bf102138de22570b2305076f8d21466093d8586f8838b4156a049b074d8266c1ee609f306f98112c16160b8b05688134417220b0906c48291413e13485850082a34410a0b4702a388262410b0427070b83e5c42121be09382cb7a41f22103b052d4cc16140604de9182cb4146c093d058e7582c225a0b0bb905d74d41613da36109282c2d14140621509482c38c4175a0b8c9082c2d1c7c0b0ee71702cc6242fb536059dac82e846fb20e731dec8386449f20d9b05cd83e6c1ee60af304f98112c14d60a5b02038286c13f60bcb07b58b7a41ade0b4505d78124c15262b9105d482d1c16ce0f97194c8294c16a6055306b283a54084a167f06b88f40249f30baf139c83dcc1c160e7b18bc8e5e414960b4b057983fcc1cb60b0716f4835bc57220b4711cc4e5e61be22c7905844c5e60a220f5107c8835bc57220b4702138369c1cce0e1706cb890e258f30bf107a482e4443720d6f15c888ce4168e0b5b021382d9c1be60e89076582c941d2a0aa506b283994501209ef02768a8224373049307618b7a4174a0523072d8156c16b60f5b07c182bcc13e60df307f98281c1c560b8702358294c358a2460939cc112c14b62de906b788ce61be20bf115c882d1c084e0da7073382d9c1c2e0d97121c82c241e920b910744837d4164a04ed074a835945011243985f8826240a220e8907ba82594135a37909becc373457b23bd987b08137a57b30df107968377c79b238d902038281c160e0f73057983fcc1b360e5b05a588b6416120b910776837d245b3051117c44f3661b5a0fa3144c8464c1b1938d982498294c1ec60aed1b0882b340ab609f3071d4ed6676320baf14ac83734168a249907b983a2c1e6209f094acc996409be0e4505018f4642ea60eb4932cc28041be2249907b98382c1b3604d1056882e441f22051106b782c2414960af3072d88e64168e0547104c8ae4247330bf1024982a4c084e0b6707cb8ca6414a60b5307c18154c16ea0d6504d68ac641d2932998249828cc1d26280902768d8424933044b07228f46251330f8306d682dd24133)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28e3854982d4c1f06055305e9826b464c1276391e18134276c723a305374ad8e23620971073083e8409e627e10ed04958e16e604f3077983dcc15e609f30745835ac13d60e4b08d98d60a64c7048d17a14898e080215471f04827c268c70fb10ee54918e0a8e34029c31c39cc1406321d1f9a887f27f47040119b2837c26f470bf105498a554505a0aad074e48e8e59fa0d9c9ed1c2b4409a2051107088b39273470df107c8898f43ac20f509f51cc28c5d472aa31a408ed242362201c9551c12ec1d760dbb07b9827cc1fe60e0b072582fcc5a4530a38572827941bca16530e058381c160e09f307f983bcc16962d2388d8897a26a470dab05d583dcc15e60e0b02798f00a7c470a0106ce829541caa0fdf079f8277c7efa0ade9e11c3e1c158e0447076383c9c092e3bc29811c9f941c15202399328d0b27f87049304b182f3463023a649de1c36747a2218ff05cc48f0e17223f429ee1cbf841ce60a0316f04970e55862f429ce1c2dcc787929c387368387444c20fe505144bb0e15e60df305d5826ac2d412ac3916186f4a65873dc9078e48b0e09760dbb07b983fcc1c160bf30cd08134456223f4384c88e3925e8720fd1f3e4dd0e176e0a771dc44ed0e09260da51faa8294a46870e35050e4f50e1b7204ee96a1c3e0c6ff9354382968db724a8711eb05294e50e092604bb055d83aec1ee60af304f98106c13d60e070a8084e6c1e093c4382718633a58870bf102138369c1cce0b6705f38385c1b2e309107444de0e133a052b059583dcc13e604bb06bd86a4c17b9358385b8813e41d620a250e204c60e1eca279090c1c100455060df09741c10041be2040d1f3e8aa0e13a20dd1058782dc435622ab49a41c2a3444052483858a8580451071e5315c84c20e14020bf104f483994390e0e9506f182c941d120a711d3a8261414a2096705a08111c1f521d869081cb4441df60f7305b98c7f24c0736891cf6846c46cf9320393fe8b00a44070a7f10014f00e2362236c9601c46c456f93403855383c5c2fb6297519044c00e135a27849001c2c3c1d3e28fc97fec3e445e7937fd86d6862c24ffb0b7305f983dcc1fe60e7b06dd8f1725bfb050d119e4d7f6080232b507208ae34611931fd88d888cf243fb0b451fc2893f46e7a1885059183c8c1ee63529025d8c30259fb0fa902348ec4249fb0b4508d88f5b251fb3d9d1f3e4c3f65b02282c907ece7b433413f7d85468f0525efb04bb0b7983dcc13221fda95bece5f41ee60e0b073d8134478ba09910b794e5f616e604bb11b687d1478b93e7d99de8da246cfb040104ce8134413220b911c7289ef41ee60e7b05918c10416860b0705ee83fcc6e920b4b135e49ef608020b73022589af2677b040105398594c63c20407058383dcc1fe60e0b05a58134413220b91135ecbe341c813abd9da4880742ca60407058383dcc1fe60e0b05a5897a2517b09cb06b5842aa417b0dcb05b5842aa5e7b0ec307ec4dcf61c16049b06da8a8f41369333d86dc83dba467b0efb04fd837ec1ee60af304f982dcc08960a7b0585835ec4bd21ea0931ec3b0c174a0438951ec100415a22a4d02684f0f608020b0b07258134413220e4115888be32407b0b73077984ecc1ee609f3075883a2c1c961d1d0e204f776099e049f189283a7a4bbb3edd04fb8fab408362d9515364fb761ce62760976ec2a34692936dd8200837c4755a040d16ce8937413a20fd107048a8b249bb2c5d18ae8157c137211b107b082dcc17e6049f07b983fcc151a0e7b06dd83a7c1ce63c5c92aec39bc33a60f91021c4c576133a0493102e82a8c1d4611b105b983dcc1df60e7302094f1764b02099c962ec2674092604830541826e46d6a11b0902ec26e47b393f9d86f88124c17ca09a506d282c2414a6046d14484f67673da11b096cec26e408020df1164e827441ba20e09074782e3c40e22871028783dc4151a0d8b1cc482c3a593b04931c8e8a8741f262f1d05b983dcc148a2c0c978ec9474177e0a8d073f8afd446da0e0b07b98112c6a3b0a451be449476148a2aec9c8ec26740926048305418388c1cf60f7305b9829147ad92a1d85228ebb2643b0b7305f983dcc1fe6049b073d836ec5dc1281d86e782a341f9d201d82498ed246bda0f730705839ec4bd20f2305a5880241f061ea89af6c112c080e320c9cf6c2dcc1de60bf31d1083dcc13e60ff3073d8d88275db2a6d1d364abb6080228ed0585827cc1d360db5179a85a141c8128ed820082b4409a230c904c88266c1c820df304e08b1d266db0a29074448db6595204009eb6c35ec1ef609f307f98362c0916306c98b6c37c41af617d504f982c241b1634089d36cfab47f592a6d820d8386c0a360f7304f9837cc16e60d8b07858c1b61de2392d04f84feb6133a0493160683dcc16e604070b2989d04651a0f130778827c4725a11d3021e83d4c54c13ead86f88124c1d8a118a9356ca09457213aad977a8f8b41be20493056283b1413ee09b9073982d1417ca041b070d8146c1ee609f306f982dcc1b160f0b08d88551c13e2050d1c96c100415a204d104e08460a7c5b040106f88b0b413a20fd11516c3a3c171e2d709116c2d14651a04f09616c2d146799342d9416890b6168e05471aa64a0b616ce0e170df082a7417e20a93118c86a441b661a5a99e6c26740926374d055183a8c1726045d04c9826e4759a11b105b983dcc1df605129d66c1434581a0f7305b98112c6f02051304fd837ec15e609f3053d82c2c4bd204429ba6c26740926324d024182a0c167e09b912a68c5d26a9b28251f0249536174211b107b082dcc1b7e0f731a4a839ec14fe0f0d07114a9361b823ac89926cee34137222f49e26c28040a8e0aa7077383c5c63120b4114ba8ead413312f8d86f882c240a1a10409dc6c39cc7c692b8d8200812ec1d760dbb105a83dcc13e60ff3070583a2c1c960bf30778839041be20ab1170682c22651b0e8b07c5869fc1ee60ff307fd83c4c3f7e1b0e9846c26744e1a0f8b0d3f83fcc4d69270d86f88267413e20ef1071882ac41612) (ReplayFast.packedGroup 6 0x49311bd8137409060a8305db839cc1372354304fe8808c5dba38750206829fc168e0523169d8385c1cf60f7b07b983fcc16e6048b116548dee08020df1151d8c9ec17020de105f08c5ee1372267b020683c3450960f36933dcdd0c60460f50953dc380c6a85327b84dc814340802099d19dd83654172a0f95022a82c041d020a5d07ae8de147ca62bbb84ba8a12a67772023176e898ec57220b47021382c9c16ce0e1707cb8fa8c69060b4504fe8d204784604bb075d836ec1ee609f307f98102c1c160e8b072582fcc789611b107df82b4409a23fa318418542c17dd2d3b82258392c1ee609f3070583bcc23623da29f1dc37c4089619531704498ee5dba3ea307d74a8ee133a0493076e82a8c1d460da3053b8117416ba0e7305a28d50c13fa0e0314328808c70ea0e7f020682d1c084e0b2706d383e9c1cce0b6707f38385c1d2e0d9707cb8395c13720a6f050082fc41b3a3c231c4d8e16c58860e8904b2899041d2a0f1d072c82d640ab20b9907938129c134e0447072383b1c162e09c7054b8279c48b60fdd06ea811d4177a0f4d051082d0415420ea114e14916e17d2259a9c2dc100413120b25074a82a941cca0d65050f8a02409da3a1b07b9810ac1dd634750f434966e14020bf106ce8b10c1d120965132083a54390e2f2b04e183ce4274e0a51057e82d0417aa04749c4dc2fc478360be9138d83a2412ca11870e4349c6e140209890592887ac1d2a0b410552839941aca0e21050f8a02409da3a1b07b9810ac09d21e869d0dc382c1df63da315b18384a78370a0105f8836745dd60f09059283a547a560d651b708a02443d60b4111a1837a41b320f2704d38111c1d8e0b1704f3890441fb921eb87d483c445f692eeb850082fc458860e8907a4825944c820e950e4383c74084a2e6b0734827a41bd20a1f05a083d044ad63da308d883e8416e61da107b9828c45179256b87058142c1ee60af30f43828c441792e6b850082fc41b3a0a9306cc814e41c720f2702538269c13660bc905288111c1c8e0ec705a08139c1bce0b1704e382a5c13ce0bd507d483f7408ea0b351c3082734177a0b4d07ac828826d570e7307228eeca75570f351f154aaae1d162909163948aae137225c29e55c124c15260553140482d4c09da17189855c267408de0a6f05ee4bcae17e20a93025283f4c65852b2b871283cc4362614ba9e95c2fc46f4222610744835b46dc1292b8798827c46b4a0b789f15c39cc14062a2b05a282cb459d12a2b84ce8124c40560aa3075183e4c14ee0b8f04dc812346b95202b9be5826e4091a36ca9be5c2d14165a09b9024683d8465963fb10e378e18a6b973fe1020983bec1bf6146b07b9827cc12c239c29b65c267415ba3dc306df4ab2e165a25049965ce38c166d22cb85a2846c47ada25e906e6829fc151a37a29865cfd2c445920cb8c7c8d2027e9734810c7c813c26e970f991cd149d2e151a3b8a9da5c106c1c360f7304f982dcc1b16354b88d88898a4a97308b11d94e52e690204bb075d826ec1ee609f306f98272c1ad60efb0703825ac7f853c4b8216846c42a8e20b51706862ca5097278b18c583f5c1bee0b1f04dc8ee2a4f170f4f18c54ee2e17e20b4518c582a24098a0e5f07af839cc7317308b14054a62e0a1a168098c5cfa2c1e2a25949f45cda2c47ca34949b45c12544b29268b878183edc131e0f2f052f814fc17fe09b91245ca22c168a350a9445c2d146117052d1a40812ec1b760f7307f983a2c17e611b104f882cc457192d0b9aa8836ea6a170e7313d94942e163a0a95028e4a42e082e044707c38a0927c17320b070f838fc097e09b91505c2d145b65320b940582ca41eee0f4f05678902e70e637b31a4a4a02e4be604c505eb82fdc099e051f17d98e694152a295505a38151c1dce0f171eee497ce7de60e37020782cfc1d7e3b729f79c39145de7099d02498fdcc17260a7705c78113c135e0f5f022e8264c5a222fb305d0826e45bf93f7395b983f5c1bee0e5f1db9c26e447652b7384dc8d5cc15ae0b77025789eca6ae7217318b983b441b1e2bb298b9cc78c5f65217385d08d9cc1b1e38729b39c10041be2247304e8837440a1a0b711639c3a2c56820d8a9239caecc70e739a5054a8a554168e3fb382a38a0925f6735431bd9c3c54452927b382968b38a7767050d19aa4aece16ae0f7711d9c14344c053db386e68d78a5b670fff04ca814dc1fee0a0f076782c7c17be043f029f82afc5e660515078a85904084e0b4702a3882cc0a1a0baf13568dc42416704df05968878a5e67052d16994dcce17e20f1d020b8111c1f8e052719b64f4ce0a1a27049699cb41462660b5707bb8283c59c531338200826746bc6099506ca82e541f2a045506ee828dc1d9e0b010740829741eba21e310c98b74c13de3dd307a28ab8c168e0f970b0088f4e7ca6342c9ee9c3cb445c52dd384fc8994c61a60ba11b6983b7c5dba0f2d1e718377a6da70df1078683e0c59c238450d7d83c8c0a220b7b0584837cc134a19789869c37c46aa609fb07fd8511415e60ff3095c83e2c66c20ef10564840e26aa70493078983d4c0a1a384518b683c8a7ca7040d05468de126ca7040d1a164994e1be2049305298101c160e0f7307f983a2c13960efb05a5860ac1bbe0f2d1dc983bc43faa1c389dc9c2e8416c22edd076f83c34175e0ba90e5f8e0942c02288311884864e09260e9316898cc4c09c60da5058983bec1ff6336107b983fcc0896040707c58dc4c17422edd11ea83b7a6e270df10a2283bc417121c389989c27bc77c60f4510094b44e1be2049307968377c1ec635910ced82c4c1df609fb07b982bcc087609db053d83b34159a09b1079982c241446290502214804e7bc60ba110118bb74081a37849df1c2c542c020f9705a38ab8a7bc7050d13524b78e474617da9af1cc78c0802099d12748b38a63c7050d1ba14878e361621509f71c399455c60b4707cb85804390d2ae382a38a094680522e387988e64279c7342504f74b38e6f6a11b11afe4938e4b2204169c71c280c6e85)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2edd1aa1839fc13fa0f0d04dc8b47c1e8a0a1f1f8f8f68c23620e6107d082dcc09e613f307b982bcc1df609eb0709825c44b413f1f87058142c1ee60af3021583bac1b960b6b18c1888ba5a3f37f719148e1d24a3f099d024988cbc62de35ef024182a0c16fe0aef06dc826e41ce627ef176e829fc1e1a05231c0fc39ec1ef60f7307f982dcc0896048b169149fbe0a2a1641021382d1c0a8e0f1714ba8a1d26bdf21ef0739826e44bf6274b023f487be13720e731477814541e2a1641021382d1c1e2e3e0514ba82a3470ea25fb07b74a3be5dba354319b7897ec685e0f6f05f7836e41e8a327a99b7c2c54092a16011a1783e5c4bf60b47123182fba62df0ba1113783c547a863a6f06dc82bba74df0e7312fd8fc546679226f941283e1c0a8e044705a38105c084e0f97155781034151a09b91ad7829fc7b46048b07f9839cc1ef611329ad7ce6bc535e16409cd7cc6bc535f2a57023f4c6be2c0237f707a2839cc4bf60bef1a178f9f2555f332f1b9786b1c534a050d04dc8c2bc12fe228f053f4c2be0a5a25dd1a4083cc44169372f85f882a4c155a0ead12854ccbe152a29549197c2fc415260bc507e28397c09120e5304b7836e46c5e3fd510c74d8be1372322f04cf82a34585d322f87868fa8a445f0f051c0482c12585f3b8b04cf4d0be0a5a040106f88d20409760ebb04dd836ec1ee609f306f983fcc1d160f4b020d83b6c1df60e4b070382b6c17e6374f06d883ec41d620e41074682c24086220b507608933c689e0be49267c124c1eca0da505028695c14a604d307094dd3e1be204f119a7826942fb1334f86f88124c690204bb055d83aec1ee60af304f983a2c08360efb04f58392c1c0e0be50a808289414a6248105844d13e14920b8c9227c3ec41dc61ee09427c28041b3a0aa7077383c5c51e9378f8200837c4614611b10568813447f460d890820896924b1f36ab07228c22a531f2aa305dc8c2aa431f282502708291c1c8e0bc705338265c1ca230289147c3c34581d3c8f87ff8c98c137d348f82068983a491f2563101e4e23e1be2049307c883b0c5ffa0dab05d5811ac1ee60af307f98382c1cf60a4b050383d6c2ca60f510291814441f060d75162482c224c1f0a8d115582b7a541f040106f8827441ba20b709607c3f347fed340f85688134430820e11028883a443b413ff7939a8afd46a9537f790cb82e8444ae32f705eb827dc169e0e1f028f8117c0abe0e731d558127c1372342d020682a341d3e325719014cbde0802099d07398b6dc14820f29025482aa41d5204d706bb82b3c165e0aaf1d558273c1372342d020682a34179e0b45024982a4c76320a4f141283e1c0a8e2667022382d1c1c9e0d6707cb8b59c14a60b5307c18154c1aca0e95021282c944f0a09ad08f58118c1ed60bd304f982a1a5b6f099d0249882dc1dba0aa30751829dc171e0ebf1d5582efc13720b451a1681034151a0e7f1ed182c2c13e60dfb02968384a416f099d109b81374176e0e8f059f8eaac1b7e09b91a1681034151a1133053f83dec21623da2909bcef5c624e2fd7181b888dc09be09b902468995a446f35431a40812ec1ee60e0b04dc814344ec53037820082e0475560b3697ebc100408823aab02874ef5e1e6a09b905008367465ae0995052a839541c6e040f12fd8277c151a3e0b1416827f4168e0ee705da4cb5e08020df1146b82e041bc20be11b29899ea51af040106f88d55c088209d106e88b55c12ea342d05a282dc441962e8296abcd95c161d35579a16810344cae3e7d1a40812ec1ee60e0b13b14d95e151a342c932bc267414ba3664952bceaf464af2f7d1a404895e14020d9d02a082ca413520da9056b82ddc099e0ecf0257826bc75560e7306e782d144bf60fcf140e8bbcc505a09fd05a382a9c15312197924b82ca415ae0b77026783b3c095e09af1d55839cc61fa25fb140e4925e0802099d1753829041e5204a9055483aa409ae0d7705a782b3c165e0aaf1d55839cc139e35a704fe8a194179e20230206826e4168a266707278e1d4168e042705b383e5c63ce0f7302038293c1526236714d383dac16a60f8304f98154c150e0d65074a81094164a0463180182f4a63cf0df105f8835ac149e2367050382c1c15e60ff304f582d2c41ce0e6504b28153c1d121f0b0fbc4839e1be20bf1074a81094164a0b790744828c43775236782498950c5acf0a3302618fb8c390e054f05528138c160a3cab1612837aa4ccf0df102498bff41d860f9106d582eac08d60f73057983fcc1c160e7b05258281c1eb60f510291814441aea0f8305848d124531535a784dc82d140a5a313294d3c124c14a6158705198721a5d4f3e2704dc839cc4a4e3aab06df82cdc0a1e0bbf024f8929e0a1a38a7947e8d20409760dbb07b983fcc1c160bf308d889d8a564f050d1993ca9545fca2be5178a8b42c69012527825f86c2c559604de9893c265475560ade9f13c3cd4720e3a269b13c292c5d86054a9d13c10041be20e7305a28809c17020de105f0838dc176e0a7718bd4809e137223c704ca8103c0a3e0b3f075f897ec7c4523c78200826745a0e32c706ca82e541f2a045507fb838fc097e0b010740829741eba23d29963c267409262a7b1aa1827f41bfa0ffd14328d51c1d060e8f0577829fc1e1a113307bd83fcc6a462d3b02458e68a6a8f099d02498ce1c15460da305c783bbc1cfe0f0d07c883b0c6a462d3b17c38382c0a160f730579812ac1b960b6b07cc8c60c08712f879ed18e68c23620f991ec083bca670f04011a40812ec15760ebb06dd83dcc15e609f307f98382c1d160e7b078d8396c1c960bf31d838120415ee0b0f0e3783c34085a0a3507c88b7a41d860f5106ba8148a760f25fb08d883dbc4046040d178a4b41e1c3e045f02af8981a720f09d91e0382f5c1c3e045f02af826e44c0f0b451aa18fab469021fd1020d4f01e08020df11dfd8110413a20dd1074782e3c1ce60b4504dc89fee0a5a30ca9dfdca7ec132a0e37059f83afc5bf73e230739897ee13720f0d17514a7ee133a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97705c78113c13fe09b91d7f591464afe323ea228c26741ffe5791026e82b74176e047707478363c1dfe2bbb053f826e41ce6337eabc8c39ccbc2209b929c8827841eae0ed7029b8922aa7230fff3c8893644151e052f021f9b0029b236991076883ddc141e25fb078782914731569918200826745776551115bf9f24409524e91058a8808a9d2337f706c283d149122052d05a38b3a4084e0e1707cb86f84153a4b111d985f2460802099d2988836541f2a0455076f8808c1b0a052d07869c2429123054733085c2460926096307988f364089a0edb04ed83dcc15e60a5b0203827ec6c220a5302998384a96230bf10b8782a4aa623040106f889bfc13a20dd115328dfdc1b0a27faaa88c37dc1e9e4511858f8bbfaf223040106f883ffc1b020b8106f082f8416ae317b04db5784609720bb904eb8c5c4149e7a10b308c3b9c1e2e25febd08c2ebcd8015a118206930441da20b5707bb82fdc141e0d8f0227826e4714d4c1184dc837c409260fff23f0813141d8a0dc505eb810dc13ee0b4f070f83e7c151a0e9f16d48b41c6a4627ef12ae51f86133a0fff3ef083b7413ba0a7704bb82e3c75fe09febef0c1004133a0fff333083ca409520aa907548135c1dae0d7707a7814bc165e0a8d073982f3c711e0e4f06dc89fbc168a0df12b308dfdc1e8a054f31b099d84134a0da527b082bcc143658e1020382c1c1ee60ff306b582d2c3e0d58e182498294c08c611eb06b583dac1ee609f3022582a1c7f394f61824982dac140e2542b3b0c2f9408360a1b07b982bcc3d0e105b05b59f902c6c30df1024983d94144a0e2520b0827ac1bd60af304f98292c140e0d8705848294c098604e31a30505861be204930f8582c14161204e308d45598649060a4eb330c10041be24c01313082e041bc20be105db899eac4c3040104ce83ffc9e020d9505ca83e5408aa0ff7058f810fc1c7e0b010740829741eba0a8d073983b7c1c320b4516828b6cc13fa4481028a82c54082a0a1507a2827bc95020d6f06f882ebca6420b47070b83e5cd9420f6504d2836948a820af3050d827eced420b09028892104080e0f7306cd88b62ed43049302258392c16960f7304f983fcc13960d6b06cd83c1c1cd60b0705d49ae02d9436ec1051283894de42044b052582d2c1ee60af307f98106c1db60a2b04f58396c160e6380b790c37c46a320b09075882e444892698107b982bcc1b360e5b28c054c861be2049302a38371c1e2e5d413760828941c4a722105298101c140e0e07058383dcc15e609f307f98382c1d160a2b04f582d2c09d20b090f8583ac45de2047905f1813c2e4430df102618138ce8420b0907588d184584a39e0ba10c112c14960e4b05a583dcc15e609f307f98382c08360edb073d83bec145609eb072d8e784160e0523111782fd409620983053c812441c260971056881044c7020a0106ce8105c142e044707238119c174e0ed9078c811a41f520f3907ee82d041efa0da0b760c37c409260be50e058106c14360e1b07b982bcc13e6044b07758296c080e0b9b1e8c9bd041d2604c31a828138c6c220bf505848e78409da049102a88262409620f7504d68dccade830df102499150414a60ff1075882e445de20b531f1d82fd4a3020d6302768390c49c55d4187b2826941b4a454105798396cbc81454186f88124c14960dcb05b58281c16120ba905299f9061462167eaf20c3ffc13160a1b051d83cec94820df506f683ec4085a1dcaa520c37c4df023d1905848154414624841020383dcc13960d6b145e82ea41fc60b7905fc813c2908304931da18294c1d0e0f8306f98116c09e96f8182498112c16960f7307f983c1c160e2d4305295ae0614a63e011eb48a38c78496381824982f942a0236110529813b40a660f1d1117826b408f20a7905265a60617360a072740946061bea0bf5027683f0c1e3a09ad05ba53a0609260a5b02ad83dcc13e6041b06f58f10c5de14a81876183e445bd20ea5072d83d6c6c4e0af307f98d4641556046b1ba55120691021641021390204144d48819b02858041f2e04572040c2d1c098e0baf078b8b78a9e030fff358083a3c1dfe0a8d07398cdfc14fd6b018200837c41ffe258f04e88374417a20df7054782a341ce6317105a28c32cec02051507a28d50c1dee348107f1812ec72860f7307b2835ac36fd7601b10085904084e0a2705a38131c1e2e17db14ba88e8c09ed62019aa1827f41bfa2d1f19c35b0061c8a254aa600c3ffc13c20f57029b836dc08ee0a8d0739897ec096d70018572827941bca16530e058101c1c0e0b0707b9827cc1fe6040b074583bcc1696378e92ffca5d4509e0e75070a8f1341faa2170977fc39cc4dfd36ff997f888fa4dff0b4512a54ebfe1c32323f197fc95fc41fe0b7f127f83c34664d24ff823f82a347716290b1b97483fe1ce6357f15938cdfc14fe3b7f85468902a56ff05151ebf4cdfe1e1a381f08994f5fe1e2a242d19974d5fe1cbe2b2692bfc267409260aa307518368c17260f5f027f8117416ba09931c3f892fc1e2a3f15073f83c34531d387f86c2814541e8a3f15050f839fc1ce60ea50786886fc23620b73027983dcc15e60efb04f58384c12e20f0490dfc923c681e2bf507058142c1ee60af3022583bac16d6358308d98d472497f0e73149f859046fee3f150b00839fc1f2e0457078682d1442060b470263827f40a8e0f1714128a8fa527f0427051382d1c098e0547078b8a09452ea2a3f9db185f6a647f0b45111fc28041b3a355f052a839541e3e0fdf059f83afc7dea3f5f05d0826e41ce622df14ef83d141bde25fb1a178277c691e280a94efccbdc4bf6160104ef82e5c691e3e0b0223827f415ce0bb4916fc59041f8e04470573897ec13be348f1f05827f417693f5f96fd859041f8e09b9022382b9c4bea04750206827f451f9355f84ce8124c4a3e0aa307518368c1ebe04ff022e82d741dde0db91e2f839cc7b3d3c5f85d08a0940a8e09b905a38109c1f2e16410b008fc546fee0e7f07a283c34143e3f1f1ed14f67e4fde) (ReplayFast.packedGroup 5 0x7d09876b96d42ba130e0f079f93426168a7909075b828bc16fe2efebc84c267409260fff220482b7409060a8305db82cfc1bfe0f9d02ae83bfc1b7e6a0907018dbfc1b9a64b0b504c6a4c6f060e7b06bd83dcc13e60b7306c58e9546dfe0dcd199a82e84a56144098200826741ffe68f10794812a41d5204d707a782b3c0a5e0eaf04e79c7c4c3e275511dbf8a094179e0547078697bc4168e0db9021383e5c2c821601197b83d140a9e3b1931b099d841b4a4f610ce896382e3e30ba13aa8987c61b9a0f2d3778810babde3713107275bbc61be2049320e883cc412c60d6b05b582bac1ee60af307f98112c080e098b04fd83f6c09e20e1304d883d8c099a0b09052983eb41f1968f187ff90dc4136e0a3f04df90d44690204bb075d836ec1ee609f307f983a2c1c960bf331b882e84eaa2537186e6905c2c6e3052d1a8e50dc608020df13dd88378417c20fd7071b839dc166e267b078683cdc76fe0f2d1ed98e52c156d41718200826741ffe7bb106ca81154087e0f2d2858519c6eaa20dcd2938813141fae0df72288549c608020df132388110413a20dd10704881c4148a30cab238c37c409260fff27d882b141d8a0bd7070f83e7c1e5a0d9f05228ed2c35154fb187ff94ec4136e043f05a296ec2f763308b21a856ec686a2348106dd8d5445ac953b18200859044fde0f2d07e38109c144e044705a38131c1e4e0f17157185f6c52ea23a306cc839a4148a6eb105c092ac2dd630e73020082674e5620b95022a835bc1bbe633104f752ac613ae72b19d9890d42a563099d026e83c0c176e0e8f05bf9d5441b9a0e733258c143422660e7b0d0c893f2d1630eb7024782e7c5dfd50b186ef83cc412c6044d076d8276c17b60fdb07b982bcc1be60ff305358101c13f60fcb05758ff0ac6630ea507d88d18c0876053b07b983fcc1d16041b05f5813c417ca04791227524c608467000b898c1004133a0fff052082ca41e5204a9055483aa41dae0f7707a782b3c145e052f079783abc0a020e5d2fa8839cc168a0bf12668929441b9a04ad0796810bcc5a2054f07a296b44c3a20aa507b28293c17722ae305a38109c16ce0be707cb859042c020e950e4383c94164a0e8904b183cc409f2041d027582baccea20df307f9826b41eda0b1b07ed8393412ea0ad4b0e8dfb4483a3096311045fb461be20d6b05b583dcc15e6044b06d58101c14363d04ad68c2e941b2209b10b108c2c41b5562d1922783a941bd609f307d5895c299a30ba114128151c168e04270b209c3441b9a2b2b14955c3467e2a050d133382f3a81a304df177f5fd46eea24350afa8c1034151a388f05e75dd461ce62a0aaba8ceaac093d675182138385c2c82049cada8c27841eae0437023b825dc13724351873988ecafaa3755105d0839cc168a2182baa8d454409460e7707c783abc16be0abf24a8c37fc13722efea8a8c3ffcb4224a51026282f5c086e0bf705a78387c1f3e045f02af826e456fe2606a528c26741ffe4451076e8277414ee))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4a324a85cf2612ee55c8a9e4c3ffc13c20b57056b826dc1f6e0e773ae4c26e48d9155c987ff9fb240a6e0a0f076782f7c087e053f055f826e4b29141c984dc99b22fd9309b933648929c1e06047706c79f222cd9304af12c751b26e5920a2f05ef82dfc09fe68b0b964c1004b9920a4106bb82abcf9115cc984ce8124caa920edd055183a8c13460da3053b82e3c1d7e045d20648eaac177d40c9879a839ccea920dcd0796835fc168a0e13077d827ec1ff60f73057983fcc16e60dcb05b58276c1f1628b117988dc02ea930e193228555260802594904c082e04f911594984ce9452409ba0e8f3e4454526aa226e49079a8bf5c14067f50b724c10041be26c490220827441ba2040f028799a24168a27e50745813c41b9a755105d08a83ad893544904ca839ccba115449bfa890344b09249312684561260802099d06ca82e541f2a0455058083a0414ba0f5d39c483ecc2c020f9705a38151c168a282529b894542e7137d8906e682d141ce64170bec4dd54417420e7307018edfc504a0edf07c38151c168a0f0d022382d1c082e04270b2089094082a0f4504f78f4ccba826ca0b344df424a5120ed105ab83ddc4766050d380054a26b9120d7707979f22675564308ae44c9a2c1ffe788904db82a3c791e0f3521845e226d162040106f898c2413a20dd1020783e3c1ce63aab17eb9cc24a612755105d082d14541e2aab07868fbcc161d730986e6888b2a6130a8d3ea858c2663c62efea184c39cc9a11) (ReplayFast.packedGroup 2 0xb5f2ba883cd4cc520e7329148d204d8516629828a83c542c82042704dc82d1c7f664670a914c12ec1ee60d6b05a283cc452216c29bc14837347e2a0e9f04dc83c346405782985a28e3d2b05353c92814814fc17fe7ec8a814dff241d9e09af20e45ff269f920a0f02279fb229f930fff23e4827fc087e7ec8a3e4dcf24d7920abf3ae45af26eb92)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb4f029783cbc1d5e75c8a394c37c41ffe5d290768838241eae0b7705478263c1f1e75c8ae94c3ffcb05204c505eb810dc17ee04cf070f8147c173e0f9f022f8297c0abe) (ReplayFast.packedGroup 0 0x1ffe4729059483b5c1eee)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b22 : f 22 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 44, 53, 65, 79, 85, 90, 113, 121, 169, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 44 ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h32, h44, h53, h65, h79, h85, h90, h113, h121, h169, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b22 b26 b32 b39 b42 b45 b56 b60 b84 b96 b103


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x2e907ff41ffa07fc1bfd05fec07f83bfa0dfd02fe0cfee09fc01fd0f7e83bf01bf61afc0afd017e873f033f7813f00e943b4a08fc0da5803f01694334a09a401a5c3d483efa0f7d075203bec0d4836fa0b7d01be0d52f875f02a941afa02a41ca502bec194812fa04a5045200bee1e7c0e7d033e802907c960f2407250d9282c900c978749034940a4a09241a7d8049078941c4a06241a25c14f8144a02250e12013ec1848084a08250e3e0012fc3f8818fa0fc503e20de282f1603c41dc506e2817106717023e04e2821f4038800fb0fde0f6283b141f780d8bc0f78377a0ac505de0162c0778398a1dbd066206dee04c408c5006287d1016f619bc0f4504de81d1006f7c3d781d7a1b45035e0d5ec1688157a0345015e0e5ee0cbc1d4506a28151012f6094401450f22822f03917819106914017a0a440245871103114088a08440045c3e783f0a0f8503c2079ec37080e7a0b850d9e01c2fe0b3c033d0e9e834f014f4127b009e0f1e838f40c78347b828f008f4387a0c3c043d820f000f43fba1d840d85e05840fdd04c2806107a1607dc0e850dee81a102f7701ee0d4282a143bb8050b0e4206428121411081bbbe00841f05078281c101774360b0cee05828277406083a0b8341007743dba0edc05058241004140dba1e040e05e06041a05050286b7008160adc1c050602810100b7704020e6e800143ff01ff3066e03fc86fe417f009bbf01fc046e803743eb83bf20f5d837e017e433f2075c1b5dc13f003f20b5d01ae0f7cc1df03aba0d5d037c0d7cf057c02ae80be412b802bb0f2e072e8197434b814bb80970717418ba045c085d873e033e400ba1f9c04f9f07ce03ce86e74173811f3007c0fbc80e741ef00ef3876706de416f203780d9d875e01674333a099c019de0d781e9d074e81a7015e61a9c0a9d014e872703277024e044e802743e381e3b038e0d8e82c74063812f3fc3a3802f20d1d0f3c028e824760e78011d0f0e8387019e7030e0d3c8687414f0143b010e0e0e830740838103bc00383fda0fed013c03f6c37d817da1c79063c023ce03ec0879003c877b037b61fb805ed07dc81ee06ee7c1770077219ed04f600f687bb60eec06ed0edc86bb036e705760176873b40b70337304dc0676806e409d811dbc01d83eda0f6d03b60db6c16d806da1d6d06b602b6e096c016d0f3687ae039b6066c1a6d0536809b071b7e06b81ab9055c80ae072e41973025c045c802e43e701e73831b02ce41a7205380939804e078e41c7206380a39e02381c39061c810e020e600381fd907ec81f606f6705ec01ec877641bb008db02ec0cec8276403b03db3e086c006d036c82b60236600d81f5903ac86d600d670eac06ac8256402b03cb30fd607d681eb437581cb3c0cb034b20a5905d601d6c18b008b200590ed603cce1b980b9906cc81660666609981e99074c86a602a67f014c0e4c8326409301132009987c603c640e321b181d19c1a301b5a0919008c02d6c3c301c321a19050c010cf07f403f486fa417d007d306f40cd6826b403583d5b817a067a413d201e81ee983ba01ba435d20ae80eadf01740e74833a409d011d200e987da03da40d5a1aac0aadc0558395a1b6905b401b4c3ad00ad2096900b40f34f07340656812b411580cd30d340534809a438d008d3821a001a4015a1f2c0f2d81cb06cb4165a1fa8032df874b034b40a5a092c012d0f16c1f500f521ba905d40ed4e0da805a90cd4838b018b61a2c09a900d487aa03aa781aa06aa4145a022c1c2d830b010b4105a002c1fcdc1f98395207cd0de605e6c07983b9a0dcd065402e6f8673012a4115209cc00a987ca03ca40e5201cc1ecdc1d980d9a1acd05660166c399836520b2901940e94f06940294833340998119b00660fa6824a402503c53838a018a434520a280229870a030a41e9a074c0829ff00140da687f241f900f921bc982f200f243b920dc805c9c16983392034d0ea604e4c03903d920ec9036406a6f02a604a68053435903c9b05640164873241c980c9b833206934149a04c8024d87130232401920c4c1f49f07a4022681d2436901692084d80d2001343a920d480549c3f181292014907c603c6c3c901c921b8d03240d24f052405c680e343b1804930e2406c68312408901093816302634031a00481f8983e201e2437121e8c0b89f80e203a340d1a1d881a8d0546c0518391a0c8d02460446e008c1f0d078681c306c360b0c030d0e86836202627806207a241d120d0c1a8983220222401121f080f09c0e10161203090e840286c1218021a1e0d07060684f814201834341a090801098782038240c120a0c1a09c141004121c0901060e06c18100812080906060004f02060ff883fc40fe037e305f801f8820343be01be3800307fd41fea07f41bf582fd067c41de203f40af1fc3be805e20df502fa0e78867d609f401f50f7a83bd01bd70d7a027882bd405e839eb067a027a823d401e801e3c3ee81eea07710db805b8c06e01ae207750dba05bae097003750eba835d015d6097401710f38839c069c7c14e004e21c7100ba0638811c6087000710f3a839d019d70d3a053a809d438e818eb03d80dd882ec408e810ebc076000ea1db10fda07dac1b600b6219b104d803dae1bb41eb1075881ac02ac60bb402b10e5880ed076d7e0cb004b106da822c016d4336b04da0058806d43d681d6b87cc03cc40e621b300b3181ad00cc4356a0ab402b5e1cb41d31065a834c014c6093004b5045a804c078c707180318868c4146004630e180618810c410600063e1fd00fd1005a87cd03cd607340bd101e886cd07747059a06e881744066833a30e9a04e8807441a683da3c1da00da20535049a0d68c15a005a21cd106680268e08d000d10fa8804d03d4607501b5105a880d407547f83540154412a21e3401510f28c1ca00ca21a51071a031ae1a340a35052887140314608501f9107c881e4008d7870d030d4086a0834003582e400e443b220d900591c3d2035220a9101480e48c192009221fd50d8807eaf81f502c4437aa03100bd50e88c1a200a22091101ea0088e1e101dd5070881840375605d419d50d0882840084787040304413aa041008118004007543daa1fe00fe1c37c017c203e10ef0076ac1bc00bc219e104f000f0fc1dc035c20ae1036a017086b560ad41ce1067081380238700700fb081d8436c016c30eb0016a8158439a819abc12c002c21e610730026ac11a801aa1f5507aa03aae1b5406610d308298009861c600c61023082d500d57c10c03aaa006106aa0fd0c1f400f42055504aa0dd0e0ba003a10cd080550268601a01e55072a819507a8783a801a8405421ca00ca181280695414aa02541c55c18a808aa08a1042a002ac3f2801421f2107900390fe0f9407950e90834806e54172b01ca0eca836540b28332b8265006543d2a0e94069586a502a54052a1bc01c95e0c940495044a802507c560f1407150d8a82c50270700e00f6083b040d80062b0e8a068a8145435801583e02c00915008a8785038540c2b0d0a0260823041428042b8030070543e820f40074186d002d0406821d400c15e04140815000a87f9035060fe407e50df282f900f9702a004a0805043c801c830ef206f28179433c83483f05200120827943880188201e587b903b94088206e41ae5c15c805ca1ce507c00672c09c8170208e50ec006c0f02c004c08039403003ecb07b2074081d9436c8350382d900d94150202801c818759035940aca09640165f0f320732832040900110303320f80869941e000e0386c002c0406020a64026587190319408ca08640065e1fa40fa503d287400340605000901008087800380703000d00828040400380306000dd28100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd809da4c334c3f992b498bed82f1c46930cbd050c4f52613d617fa96a4c7b342e2535498bb18358c12c60d9318a4c7d4c2e2521498672857f4726208ab0555828cc1a660c4b0ba587e2c13aa09150f528265270931fab05314a12618020bf104758296c5f1317410448826224f131e4d0f1282e142e2533898621831b247131e4d0b894f62613960d3305a54d6266ee20b0292c4c787412560d2b0519878cc18d60cab1be84da2617360ceb06dd4ea2610022571062c4ca26195a0b630b5e87af42c0534898f5485fa249132ad10ef64e2262d8e1dec9444cf644160530898b0c8ab447e131f3d0ef64bc262faa097c9b84c2a442e812709869e877b276131f2d1584c27341311330985b18598c175617ab0519878cc18d60b6b04c987b8a421308530b894f8263be20c6b04b5828cc3e660a8b0b398b02244130c8505044f02674e216629604c2824190a0ac49204c200473c20d809404c2004195a0b250b92857f416a20d031df8cd50413a92bf1851c87ee267e316eb0ff548fc611d61eeb0675827ac1a8e1fa714e04a7c653621ee298f8c2d8c3dc60c230535878cc1b5526f18b31878742f5632f18f19834aa45e31f330f554f3c675a21eaa9678c77c452620a089278c5c545b220b029478c78cc1a9530f185b1827f457422f71940887b8a6ee30a33045549dc6195a0a1d040e8cdc62cc623719aa882c0a7ae30aeb0b758266a6ae31eeb0ba0495c615421f989cb8c5aac16661e8b0562485c613121e2516888296a6ce316031aa88598a74e31f830f714a9c616c60c330499828cc1a660bab1038859ac686128718f7185b0c16a520718656822ac1756160313d8c7e7414c53bb1865682d8c636216030fce833f414c61ee305d58a6c614660c6a98d8c2d8c11560aab0519834cc18d61fab0f7185b0c14c522b185b1830cc12660a330699822ac1756166b0b018fcc614c62f31852987b8a6e631ee30f99825aa76631705061c824e2666316630ff6831b27a6308ab1698c28cc10153531869982aac726315fd16184a4c6195a0b630439829cc2ce60a33069987ccc11560bab0515825ac60612c318fea8340a68630a630b3185b0c506308930f714c0c62cc60c6d0ff685e0c6fa3160304fe87b8a77a317830f714af461a660a2a99e8c28cc1a66082b063582aac56c125d1855682274153a085298e8c7fa41ab23ed18b8c834625da30a3d16684db463f0609929368c21a41a093ad18f9987eca55a30aad0b0c85d743fd13cd1869987eaa59a30a3514684d34610560c6c9268c9e043fd138d1868c82d6251a325211c508d2847ea309b30fd9828cc3e66082b063587aac56c1235186368f5461466082a96a8c2a143dc5355194c887eaa4aa30dc306364e5463f06166294a8c36542ea9315185bb85f0c3ded3e519d2885eaa5ca30a3305d54d94617562651851985c2a74a31e330f654a94616fa08529928c27ac3cb609889e28c27ac3f352c5185568357412ba1ed29c28c5d8c14b60d5b067585fac1af60d47063387894115a1f2d05268bc427b230b1516c8c2aac6b230d330fc54964618da167d05814a6461a660aaa98c8c81041311219185f885d8c3cb6177b0ba387e9c522209890f9687b241b9a1e250fc985c4a712309eb1448c5dec3c4930918f12882463f0a17129f88c5b4c3c492f118b6985c4a6e230bf10bb1837343d9217130f1282e9c5a230ceb06bd4d44613d6177a9288c27ac2e8d391186e685c4a522317470fd38b00411593e11855685b1c3d4e1ded0f31835741ac53211840083604782316a104184b04610021df10ff0820442fa128118515834cc2cd5201185f885d8c14b608db05d38cd8277c30ceb06a34af8618020d471ca0833ac11c21ee11e30497863e2617129cf0c32b416c60c331d708e2827dc30cad05b1821cc4a423ae1851985af43d7a35009170c2ab4123a1f1d06b14d386150a1f989270c83041a06206104a2829ac3cd61e3305998302c3fe6304095b0c830458c1336184c485c4c7ac309710422827226ac308011a00877c272c308010b308910262c3179504ca4858612fa0b029f30c786464012e618b82879e4117126618400832042cae2c609930c786418b1226186758f18611d617409630c32b416c620610f5e8ae8451821ee29030c32b416c61e03068185af477431dd30f714ae86195a0b630f5e890827b430cad05b185c0c3cae087705a782c7c177e25211c508d28413661fb3051987ccc10560c6b0f558c88269430801119089b0271430cad05b1830cc126617330519834cc3e6608ab0b35878ac644123218ef88358457823bc1050449486195a0b630439829cc2ce60a33069987ccc11560a2b04b58c88641821ee30ee98a3041a0624218b7e831b270431df10b0f8282260431df10fff8207c14112fc185f882f243f9209889de0c254410612bc18688830c2678315fd068148f0617361f9b0675827ac174e174714e0cb0043e5931c1855685cf4127a1dec9760c2004658226c186c0859442cc208309960c20043be21fe1040887f4269831df105b1820243dc528c18ee9829f4160520c18ae9827f41a052f418f1987d2a6e8309f10af882dc456831fb10ba04cd062bfa0b510f01857546a8308ab051985d2a72830aad06a385d1c19d609eb04758331c3f36083b0ef6857c4127a2781050c4b1061ac21fa50b8a491061ac20d809c20c35c4508316b106784c1063c321f989020c33ac14b53f8186c0878ac3e66173293c0c3004155a16e90bae85d047b0316210b0c4b6062c9208ac9ac0c34f4143125818675827ac11d61f9b10c0c5d0416e209f09740c7e9c580230809340c30043f36083b1640857c42c421fe89640c30043dd61f9b0ba0835c413e130818f8d8796c2e8e09310f1882fc43e5a08ad0b648792413113d0185cd833ac11d5350184558780a4a030c050b3c82b1252030bf10bed830ec19d61deb052d8216c13121e7104f84c8062db217989100c2a1413fa0a589600c90042ec53401940083602480317d30fe985c4a500309330699829cc1411) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d958b3882b441391259586568d5e414c6166306e18310c18da36958415878ac14661f3305c585ccc792b396117544b25618021f81042087d04462a085706db8593c18be16df051e828d413b22024998ac5da416b123158bb18fd141b322a150aee828f43bba09df0b8982e9c19d617db050c85da440892a15960a88852642b0c1d06d448856482a09d91c0a4b05610022e8506564905615ce20049c0ac2004195a0b63177287c0c110616570fdb87b7c1a7e17a3051a82eac10d60a330599830cc10960d811cb08279416292ee58bb1893142e2617a70fd385bac13d60bbb045387aec1472342513b28ca243c7e0d6f05558f3447af127658400877c45cca32a50ff0820442d2e1f170ff3828d47af21fab069982ecc3fa12e658400877c4195a0b310b9887cc410120b010f9b824dc3bae09790b21828d42f863d7905d585eac3f56086b0519878cc1a660b33067985c2c10560c6b068582aac109616b9069c8340c67521de9062e835a2654b1df1065682d8c584a1eef0faf831bc12f216431ebc82eac2f561fab0519878cc1a66087306358342c13161ecb05b585a2c141209b1040282b14167208850f718363413260bb5060e879f42cc92c25851a88092684b0aad0f3887ee4177216dd04514809612f239c49fe2c2eac3f56086b0519834cc16660c330415831ac1556084b1cb08cea2738b08010b218598c438b0bab0fd5821ac14660d330599830cc1766084b1e62c360472c23c11058a493163cae087705df82cfc76f209de9fa2c27644a8a17030f2b821dc169e0b1f04af82efc13be2ed10bd74951618020aad0bb185c4c174e1fa70675827ac173617db0b638c6142bba16190b1087ea419e21ded0f3883674408b0cad051e87f743dbe0adf05478227c3ebe0c6f0636825e42c8617c304158b94410c531858400832b4550a2e85869282c94113e0a351b5c4aa163be23305060482f9c3e2e09790b21828d42cc60bab0fd5828cc1a66082b063582aac418226609982c80144a0a09b70fdb8bbe413ad250585b18f814600a16e3147c826ba7c0b0cad05b187c0c11060baf0f6f85e8c146a0bab0fd5828cc1a660c3305d98bb02600b24f91fbc4801610021df10656858a41a521f570687825e42c86166305d585eac14661e3304398342c141209b1069c4bbe63be224f90404824dc12f21643051a8598c59f30bab19e887eaa49f330f90f778a3e612f22278987ccb34476f20bee9fbcc283c13ae08af05578ede6146a2b799abc825e446f316430b314f5e63cf217c305314d5e61756086b051982ccc1866082b04258e5847e5136798438833c24cf30cc31f084e9e6118e17eb047d4c9e619921e24913cc77c42c86166305d585eac3f560a330f19834cc10e6160b068585a2c1412080504d88ecc415893db9855687a546372091d0ef64e6e6122a35310fc54c6e6155a0c9505ae87a525d73203906004dae62fea09150425825e42c860b3304358598a5973080d0faf4d2e617e20ba70633833ac2fd60b9b05ad8356c1312099105d8835242c5a15f0919cc2fc411d61eeb0675827ac17360d470f2d857c47ad208ac971cc32643d322639864e85df274730c9104984a8e62be23c511488488e61802170d0af8827c43e5a1e210fb8833d41929203984108588419312fd98bb182ec42be20b9b0fcd833ac13d60ba70bbd89e24522125d985f885d8c3dd623f104f587b343cb61fa7148888e2413112ad9840082d8471d122d9851e8a34279b31df304058f98269b309fd050287b8a71b308010530825841b0120d99fd48e1a27eb317210fe84bd6617361f9b062d833ac13d617eb066382e9c2e8e0da715344956610021df10619821cc42b33d2906c04f966565228d0972cc32b470d217e91a948340c17d20c1d062e831b258b308850f714d1663bf617fb0ffd833ac13d61deb066382e9c2e8e09a715344ee66146a089e95ccc21cc14e60a33069987bcc145638690bf44e66615fa0c6c94ccc59ac419131998b47822f46d313e998bf587b1c63813699860082ab4165217290b4783064161a17db041d830ec19d609eb0ef582e9c2e8e291104d38d5a24e3309b30bd9828cc16660c6b0f45883241589351986c4826224a330cad0619824cc2e660a33069987ccc3de608ab0b35878ac2fd220c9063683074160534198400820ac3c560a330f99826cc2e660c310588836024fd30c33049985ccc14660d330f99822ac2cd61e2b10648964253d30cad04d98d4a41466167d1a684dba61b0217e90f60830c255d30aad05f5895a42fd60b3d0f1e87b1c3bd938e98f308360251d30c330519832ca41d30bf1047587bac19d609eb05cd8796c522215f11eb4c592413112d699328832e26ad335490f96495a611d61eeb11f8833ac13d60aa70fd38d5245221266985ec87f64119d2a69855682c34115a1f2d1aa48d1a63c7a0b3d0ef64e1a6195a17dd1e644c1a63e6620698f15831b27f531f330f154bea6195a0b630b5e87af412052ba98bd285c5267530cad1594883242e2a0b15058182074765129a98bec8203a63531dd90457486a62fb20dce9f54c79441b012ea9840085c54162a3f290bd2827947f0122a9840e8217418d92ca98bd28360269533ee11cf08780c79e234a09854ca3444153342915944fca6195a1715058a82e9476531ee506364aca6195a083d05ee831b27a530a5105044b4a62bfa0d2e9a94c26cc3f660a330f99831ac3d5634c89f14c365419a92e29860082ab4165217290ff44a8a64192322994d882e2a44530b8b0519821ca58530d5104184d0a610560a2b0f15828cc1a661f3304d9829cc2e6634a093e4c79346b913bc98bec8273a57930a3304d9830c247930d4904488ab225b9309eb0b634d7263f9a172c92e4c5d8c11d61eeb0675827ac14ce1fa710844db26189a082d1d64c22d43de92ac98ffe835241b220b349e64c30f418d92cc986a882822699320c905814932613d61fa69c64c2e9c2e2528c98f8682c3415ed20c985b18574c77412f49851985daa6e93176906ac49d262dca) (ReplayFast.packedGroup 6 0x2ac3167e8c5f255870bf10b04883a472862cc38fcd827ac4d3a29109c61c2fc42ec62afd0b048b90c2fea20e91ca182e6c3f360ceb04f582e9c2ef6291116008940a72870c0104f8857c4176226bd0ba04b90e18022b83160082e9c3f4e0ceb04f582e6c3dd63f8317c1857c41762174104bc88df27f0709f117c1c78342e1a0d8f126e82a3a57070bf10bb1825e453ba3a8311be88a0c13e20b9b0fcd833ac13d60ba70bbd8940c52213a8394818d00c51062283905e85dec2c8609eb142e87e6c50812883860082fc42ec620e904f885d0417361f9b05d8833ac13d62a3905d385dec4a0709490f268c24252070c010bb1878344bb2174105d8857c454720b9b11e08793419d61ecd1c644d00e18020bf111fe883a42e820bb10af88a8e41736094906758bf643d361f7091fec3004417a0d7b0bbd833ac13d608eb0f4d820ec2e821f71040789bf62ed20ba90ff44abf659fa2b7c997ec864413d61f9b185e4b3f617e22c0105d38319c19d617eb05cd8356c13120b49100285fd462392b7d9fde8c5f44009237d85b8895f27afb1e0f05b8879e44afb0d8f0638835c44839317d860082ab42fea219104f587bac3f3617fb0b63827c42be226bd0ba087884141a0a8f0f4a8c6e47e113fbd85f882d2413120a5b0b2d8796c19d616eb04f582e6c1af61dfb06a38266c3dd624bd0bfa827c4757a26bd85b88f872757b0c010ba082834101a0a8f06c785dc4447124bd84bc8a774417a30bd922e857c2417b0b630f068363c2c863d6d0b318340c175617ab0519878cc2e160c6b068587b8c3c720953052987fe419721e2504c28783a547b0c0105c08ef741a1a08710b21833c42cc60c7106b882eac3c1e0a330f8285c2c11713bdd84f88b20418e20b710f078363c3e0a3d791b28822e253bb084318ce881742cc53edd85b183394122a0b8b0fc5828cc1a660c6b05558b3763dc61efd06814937617e209c505e28b004174e17a70fd38319c19d616eb04f585fac17360cbb0f758356c146a215d04c482d247439215d860082fc42c1209791eb68340c11fa080f1a5c85d045f3a0cf1122ec5ac470bb1643142ec598c1a72205d8bd5878cc1a152f9d860082e843d4208d89dcec5a2c15892b9d860082fc43c6209310468833445f11259d8507820d45539299d8b21834e2633b09790421830143c712e9d8b8687f54151d269d8b26830d43d1d2a9d8ef882d8c5a3a33c10455832ac14661e3304398202c18d60d0b050488c743dc60a0504bc8210c3c71231d84fe8d3827a3b1e9104984b476190a1f510afe85e647a620d02988ec27c412e23e1d84068363a5c3b0b6305628d3643f313a1d8f0685c341a1a3b2c910ec7b2440393c1d84b8879c41b1e241d8f078f5e42f8636510b5c4807617e2176306648211413e20b9b0fcd833ac13d60ba70ba38d7b62e2625ed842685cb273db3d790be18b5a4175521ed8fcb826dc65120aab1936834cc1ac217a50fc585c5279db0cad04da85e8c174a25509c76cf5b41a060b0310608a5b417560a330415831ac58c12b6d86568590c642a0d389eb6c2aac4f5a0d330f618e12272db1f9d06364a5b6195a0b6305318598c14a61f9d0fc187fb47f592a6d90e28200264db0801045582aac3d560a33069987ccc18661f8b0fd98f3127f5b1ee31408831b26f5b171d0ef649eb616c608ab0555828cc1a660c6b0fd58f0226b5b0c6b0b35828cc1a660b8b04998f2527d5b08ab0555828cc1a660c330fc58f252655b0da9059c48ab6195a0c330b99828cc3e660b8b0455878ac122a0b03040e831b26e5b1ee314608e662765b0c010bb18274c3fa609c505e282094144a17d306168b25413b234cd0b6f8327c3dbe1f17049b87bbc151e09df044f85a3c2e260ba70bd387e9c19d616eb04f585f6c19b61eeb0ba082c842ce209c9062882b44134208af041a857f45d9a15dd050c4bb363be224091f708340c14121eab06888f3363e661fb30fe84d33610020c01065685d8c3faa314d049283494164a0c8f062f8257c2e260a3d0bd387e9c737216eb04f58ce542e5d314d851e8200418020cad0bb18963414521e2904948223c2c9e0b4f0b8985e9c3f4e16eb04f58336c3dd617410b388272418a20ad105078e4c42bfa08ab1698821624b1b08010bb18afd41402160106b08b834451a174f06af85efc641a17129146cd434174e17a7067585bac2fb60cdb17868793c14be320c9786cf1544b2a1e7917148ffd4641a0c510437879c41391350d8bb185c4c157a093f1b9a896543cf221349706c5c0c177e0b3f12ca879e447a9320d860082e9c3f4e0ceb04f58326c17361eeb0ba0859c46cf13ff59e2a820c41766359117544efd619ca39b895fac200418021df10bb1828d45eea0811060885b9c1a2e08570f2b85a5c2e2617a70fd385bac13d60cdb0f7585d042ce209c9056882f9c19ca39310afe8efc25eeb08010600832b416c61763173a8ced42e061f03044185d3c1abe17bf0bd185c4c5d6a0baa973ac30042ec608d7051b826dc1b6e08770f9b85c4c2f4e1fa70b75827ac19b61eeb0ba0859c413920c5105688852413ad33b58400830042ec63cb5055e8793c14be0bbf194485c4c11562eb58fd3828cc13d60c330f7583604164217409e5acf1544b2a1e7911ea8f4d4666a37351d9a85c3c45b2160e9b9ac587c45b20dae9d9ac5d8c65aa1712999ac33bc45b21f2e9e9ac5d8c426a171305d3833ac2fb62e291a1a484d6155a17630ffe85ef410fa166d05b682dbc2ed20b59156a822ea686b0aad0bb187ff42e260ba7196a833ac12da1f6d043785f6c178e176911a448f56155a17630ffe87a0c1b061e6d0bb687dbc7b421e710bd787ee42ed20dbb156ac33ac569132d5840083004174e17a70fd38219c19d616eb04f5877ac1a760cdb0f75824ec2e820b210b388360413920c33062882b4414660b1904d9822ac3fa20d030581824445a520c7d0f4c88b64119d3c55860085d8c167e093f04cf82fbc171e1713116c85e9c3f4e0aaf0b75827ac672b0cdb0f758f6562e82))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcad05b18bc6c3dc61fc31c4d831b418561e33057987c2c49370d690f5c4e26e2cfa09a50581893c41ac2326c978dc32b418d6166b0519834cc11560a2b12c84f46e17e20aad0ffe837342d92308b068c8f02a42371e7905314f86e3eb20b5904d085b424c370aad0ef68a86e18d22ad0990dc31b419fa0d029e0dc3004193617db1ec0821c2703720c9140dc340c60370cad05b187bf46e592feb850c82ea4174217409df5c2dc43f992beb85568fbac2ec523eb85f882a9c6dd631909af5c30043dd61f9b04f8857c42ce22b409f75c5a0c3d061e629b75c2fc43d4e0da704f585fac2e8e0c5b0f9682b2413e124eb95d587b8a71d731c10b0c4a3ae18020821043887e343f212f6b85f8834ec16760ceb0b758296c2f360b7b04c48c9e413e1256b85f88581474d61e99059d85bac2f360b471335cb6042be13a6b85f8831243c9215f10456894443f35346b8f528deac122a1dd30fc58a64477553fab92708ddc479b137ab86728ceac7db93bab9f6e8aeae3cfa0b0299d5ca8a4122923ab8f75820ec143216190fb489f4a73573ccb06814a6ae195a0b630f818220c18c60bd311b849aae17a627ad05814aaae179e1ecf0617858bc2faa164305e98ecac2cc528ab868c822ec144e3c0a9f95c5bac15d52f2b86618798a6e5709eb041d8b8a276570cad05d587eac14660d33041582aac4a570b030681859f47331312b840083014108616630431858f43fba17c3061c8c6747857093906e0836a268570cad10158598c14c60a4312a8480ae5f960cac9fe5c2b041b512fcb8fee8777418d927cb85d387e9c18ce0ceb04f585fac2e361eeb06ad8ae727397164304314a72e2fb62e2898e5c5bac2ccd21cb8f3287e3416a92ecb86a3822b26d971ec304e1859ba7597090514454ab2e14660c6b1165c7bf43dc53ccb865682d8c4e961ee30635859ac14660d3305d5828ac72da0a6293a5c32b416c60cfd0529831b458960a6296a5c7a341325354b85b18202c18d61ee304fe82a1418b13e4b8bd4877b25c9708010ef882cc43e6209389525c598c40ba09389125c25e468953c4b92c482d8a58972e5104154d12e195a0b630b5e87af415be0bd3051e8590c6ce1378b8ef882d8c13f20c3895c5c210c1671338b84f985fa247170cad05b1820ac18d6388a92c5c30d412f9398b9df08296a53170cad05b18224c2f06396d0b014da2e2ec60ba704b38d5ca551725d904e688fc245171fab069982aac13b232889245c226c71e5388b9de8831b251171e4d04294c22e2ec6177b0fd38becc3c49370b8b89821143c493b0b85f8835ec11f60ceb0bf58296c118e3b089285c2d8c10e61673051987ccc11560bab04b58fcc41a053a0b985982d8a54170b630b498324c66e13c0b8fac8356419ba0bfc9205cc02c1801380b8bb485ee250170c6b0f714c02e3c62093104688dc225fe70c6b1bf9cddc41a0527f386ae877b277e70aad052d8596c3cb60ceb0b75827ac2fb60cbb05dd87aec2d8e1fe9051c85ea42e3217b90ef687d7416b122f385198f3ce136608309679c2ab4107616c718444e3ce18021e311d1c823442e813f7385b1821cc2ce60a330f9982eac12d61663053187e0c4ae535738f6985c4a4ae71ec30f714e5ce6e662cb31f39820d455653e7385f882b642db20a0f04078decc6e4532738bb182e6c3f360ceb04f58236c174e177b04e4878941b9a2fb38f0285c4a6f670a5b0f2d833ac13d60c9b05cd85f6c3dd629dd14d98e48c13e129b38600878341b1e20051d918a8f43c1e26fd0ba04aace5352259d157e8988c49452cb385f88c4cc3dd609eb0f2d8dc8a616708ab05d582c0c112616629b99c2fc42c12223305e28b004174e1fa70675827ac17361eeb17198c4ce18021ee1047085d025c670c011fe1833c45d8617411a5c8203a446729a916194f0ce11560b029619cc0cc141e16d912ce4e0ce3f4e283391c48a4426067325314e98ef4c642609d915b149f4e175217409de9c78341b1e24231fe1833c43f3609eb0bbd8984c3c4929d384ec8b34c2e1a0a8f0fea830043dc208e10ba0823ac19d60d7b18114b34e180239530f70823842e8208eb057587bac2bd60ceb0b75827ac3bd60d7b06a38299c17761fa704dd8d98a72a70c0105ea8b64c74a6174112ec8a94c48460d8e9d29c33846b252a539bc982fc264a70c0105f8831c45d8629130478827647d260bd512c98b64c2e823793847587bac19d609eb06bd8a4447b2709490f124b64e13c23593851a82a3a4b270c0112118363c4bb21ee10ba04fa4e180217630f7085d0411d60aeb0f75833ac2dd609eb06bd8351c13360cbb0f1d87e9c4e261f8512f088b8a4e270bf10bb187894129209050b028978a5a270b030b318298c14a628309489ce84c2e1a0a8f051a827644c4637c29309c5814101d3a1397718884c64270bd515e14884e13b20bf10bb18a77445c61e25052482524120a16050af882e6c3f360ceb04f587a6c2c7608bb05d385d1c4bc70d190b898ca8c2e5a0cd3198a87dc25dc70d7b0bbd833ac13d608eb0fcd8970a45c70b630582826143c1e2ea3045c828cc3e1608ab05d5878cc1a060a6305358bcc256c709f105cd85e6c3f360ceb0b75827ac2d760dbb05d38599c2ef617471b31c2fc42ec60a3914ee8be8c2d8a094904828ca8c2e5a171306c787d4c76461fb90f074be8e2ec61e25058287e14130a17130f07879345d460a33045582eac16061663063e82e0c10a52ea385b185c2c18d60cb91551c270c3dc532a385f885d8c129209051a51cb5242e5924a385f8825e4724609f105cd833ac14b6372384c482d2440093b2385b185f0c7af20bab051985c2c18d62c59065c4e48e17e20c711e0e8262414b60ceb05cd8c2f24c471e0d0496825e4400a29dd05a488a0c5d8620229211c2c14130a39ed0f074c08e53ba20bc9011ca77447f93fc38b58825e470b937c39c618db0c5d3a2bc391e18b3f47d8523c385f88582441d22cc312e1c300413e215f1176182ec42e813ec384bc8cbf25d870d711ebe4db0e2fea) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17470fd385c4c3f0a1ecd1eb0878946546098891c7c2ab42d8e1ea71ac7c77b44b1f0963068e8798a531f0ceb06634c63e691e0b031d47832b47332277b05b14ea3e195a0afd0636820ac146616cb13874d23e195a08ab0519820ac7331308f8600879943f620c951b87c5e842e81270f85b182a4c11261eb49987c7bf45d2d230f8556820ec2d8e1ea71bfb8c7043bda0d2304b14843e18a20b5119078275a6c1f0bf504f88e83e130e2a0f867582e6a641f09850bb489a0413d61e3b055d85dec1ab21e25068c85814520231d09bfbc2ab471d631c10b4e8358a67ef25110b9648fde16c621b7133b8e7dc746e297a9cfbc79e41af23d9b05b188ddc11263b770f71833f41a0608ab0655828cc3c660cf3062585d2c3f96082b059587b2c15ca328704ca8f2da76ef0c6b15bbc28cc1156219a91bbc32b416c617a30fce85b0c1a0608ab0655828cc3c660c6b0f658eeda4cef0cad0636820ac14560a33069985b2c11560bab0b358340c16c62fb7044988b2a5f6f0b630bd18294c776f1ee3054987ad2676f0b63053c896dc5b6f2a170fb1880da4b6f0b6314bd8a82c11262a4a90dbc32b4160608ab0519820ac456e0c6c955bc598c1086297a915bc25e4426d3cb785b18bcdc3f060da30f71833f43cba096905a8827525e6f0cad0fff85e8c79da1f9d0b6185b342da93d3785b1884dc542e1f63101b8f66c14861662909bc32b416c616ad14bd8d0dc746f089305498598c2f561e330f6587ad2686f0b030555834cc3f5608430b31480de62f60cac9febc20043be20cad1f7387f8410220c110fcb82f4c65ae16ad1b6b82c0c15560d330fd5825e472a2297a9b6bc2d8c12f2297b04498b9ea65af3cd71a9487f4279af0cad186b831b410560a3304d987f4261af0cad040e829f43fda0b631ecd8fb742f4616630f3c87f44597609b30f7e8594c1466174b0aea4855e7b363f97057e82b9466f63187068182c5411560cab1033828cc3c660c4b0415831ac1a5625c69fcbc885c692e22ad1f4b82c0c11560cab0555828cc3c660d330625820ac18d60d2b0fc58971a7d2f26171b4b4ba5e3cfa1ee29b4bccdec1a063ae7048a822ac2f2a0a33062582652692f08010656878542dca0ce5130b8cdec630e0d0306c0822ac19560cc10519878cc18960acb0415831ac3d960d2b0f9a831b44b8e1fed04da4985e3dfa0979150bce1ec6cf532178b3587b8a442f27e70f7e8c05c195a2889058a8b3ec7375301786728e7ec637622a70f3c8d9ea4fcf080106568cdec630e0d030b8a82c54115616e505198360410561fa506364fb9e44962f469773c200464da09c106184eb9e100209150b608b4ea45cf08010ef8832b416c6097914bd8e82c54e22a0b0fb18224c14662ad913d68598c10e6160b0b858340c2f56086b042e831743f3a1e330599823cc1a16084b048a85b041b020da90f908c67457160c3904d887ae43e0a0a089033c200415ca0afd19bd8340c122a08ab0b60828cc5a760c4b18b04d69e59f622a710534e69e195a0b63042e87e7419fa0b150f718212c11260b33043585e8a454f0c6b0b35828cc1a660b8b0455828ac614f3bdb06814829e195a0b63129382c541716084b19bd828cc1666082b04358ab1c18d925278400832b44c4e15e5042e8cdec630e2ca90b8a4989e10020cad0636820ac3c560a330f9982e2c2e6625869c13cad1c160608ab065582aac14661e3306998312c10560c6b069587e2c3f5639fb12e3c32b416c62cc7048a87a942f4a0ba504ca831b45a762ac7867e87e743dc61f830bd14b31e10020cad0f0a832841b020ac112fd8fd1e18861e1c97a3ca11c174a2a4712a385c52568f0c330499828cc1a6608ab14cc82c0a4a8f396106b0824cc2e6631871936834cc3e6626478b35878ac60352a4785c587e2c66f60a330699820ac18d60aab180d4a11e195a250714c3831b410561e2b051987ccc1716173316c38f61e72c20b1496c3c200472c225878b8a85e944e91298785728fa1a630f0c33107d824ca7d0f2687058a82bf466f526879a438358464da219a9943c79f43d4a091519dd8cdea690f080110648300c14d6166b0f358cdec3c660d330599824543e9609330f2587a942f4a0995109d4941e195a2a071064831ac2cd60a330699822ac145639990f014a81e195a0b03045582aac14660d3306198312c10561f8b063688fec15ca09150f5285e94132a0afd169d48fee10022889127885794595125fb8572831b273f70801065682f4c160628891278822ac14660c33041582b9418da3cfb8fd289d2259f70cad053e820743fda1715145d8cdea41f70a330699822ac2cd6397a93bdc28ac76f70d330b3588b2a66f70b8b0fc5828cc1a660c6b05558e5ee41920d0294bdcc6c47355317b86368f32c6fe6082a973dcf66c2cc5367b865682d8c3dc63a0b0519820ac47160c6d0b318d5445181387b8656831ac2cd60a330699822ac17560a2b199882c0a57771efd05a94ceee195a0b63042e833f4122a32290f714e6ee18da3d5105c54c6ee195a0b63165d831b418560a2b0f19834cc1b56166b06118ccea59770cad053e87fb463e217a2945dc2d8c1716084b051982ccc18d6086b0f718294c2f45333b941885e8a46770afd0f7e89f6a5a7708010681822ac14660c330ba5884ee1b02172104ea4b8ee18020aad0af882e6c2f361f9b067585bac13d608eb066387fac3f76177b0ba0877b43c4a26d1069049f6e5e361ee29dedc32b42e2a22a9058a48f6e1002171518ed827045792082a9cedc31b419fa1ee298edc2004195a1715058a8b10413820c6d0618821743f6622f106814b36e40b60d61146d828cc5eb528db85c5822ac74162c411cd54bd6e195a0b6304158b96c2e2a1f8b0425834cc16660aab04358340c14c61663052987e7447152e5b8400832b44ee209c10636830c417661fb3069987ccc3f161eab058a821741a05205b865682d8c54da326d0b3182c0c1a0608930ff68f32a7b370bab0fd5828cc1a66082b063582aac5035219b857e8340a7d37) (ReplayFast.packedGroup 6 0x1747062d857c413e216492e50cc97c6b916ca186818cdec630e326d3250ce584575144a1856682d4af1431e4316a556286180215f104f88c97c65be7f210f5085d62fe430c0105d087dc2de430d0305a98bd2411555721855685d8c3ffe0ac30fbc8ec7ca3820ced0b768244c10ae1ebf321088dfc16dd4d2185f8827c417360ceb052d8221c130e0989045a827342be95121867585bac1a8e16471ae45788618020bf106bd82dec2ef60ceb0b75827ac11d60a5b069387e6c3d4e15f104f88798c55be17410b3882624a84317b1066159086938245c1341085b14f381682185f8832b466fe1f9d0b2e8370c1a06093f045585dc4146609f104398202c17361f9b0675827ac14b6177b0f1282c141b0a098504c4836bc1b120a5904a88e0828b8309c53ce0ccdfc1b865941049f527063c1a7801049f54706a70209c528209bb02fd8315f12ea0827c2dd830bf10bb18f97cb9820c8d05469940446fe1e6f19bf8370c147e17712160c27c4741e15f4ae60c3004155a1fff306085ca411520c4f160085e9c46fe16eb048782eec2f7160c1bf209b50458020ba70fd38319c19d609eb0bf582e6c3dd60d5b0af8827c464be5d4111bf8cdfc1b86166eaea0d050417e16d418fff88dfc12de337f32a0c7ffc1b86163f2ca0c5dc413e20b9b067585aec1b762bf0a0a0ca97c59017e4186568cdfc3f3a0a5d06e18340c66f608ab065582aac14661e3306998312c10560d2b0fd59e1042e1a1e0d0faf85a5c162a22e71c135e1063ffe0b970b1f82434fa020cdea820c2ab42ec61fff06c1836fc46fe1f6f23c087834f0020b3ea3c0ccdfc1b860b3f0bb8827c46d121fb8a9c0c2ab42ec61fff32408360c2c261e5706df9d20466fe1df105f8832b43f3a165d0681822ac14660873040588dfc1b861f6f059f85dc413e20b9b06758296c1b761fb9058283614130a09890bd78362414b21f5105045d2062e1a2ddf04ef59206b2021fff1f2f9b404172e0cad0fff8cdfc3f3a0a5d06e18340c66f6163f0455832ac1556090d0519878cc1a660cdf0625820ac1a561fab3e80c2c5440ce25c6b680c5c343c1a2ddf3c0087d7aca031fff0b9f87834f401590185f885d8c3ffe5a010446832342e7e172d0ba3827ac3f3609f111bf879bc2ee27a01bc00828fab4030c010556920042e5208a9360088dfc121d7c01850487c144a016c01ac0085dc4f0020b8eaa00c5c4c174e0ceb14e55e00612f233ceac00c27c46d120878a400c32b4155a0b630fff8bdfc7cbe237f04b7893fc13e20b9b042d833ac3bd60cc7061d883fc66fe0d9d0fce85b0c3bda0d030f71822ac19560a330f198582c1a160c391d1f4d3fe2ffa368a927fc7ffc2ee2163f06e18cdfa41ff337f1b6f832b25eff3d7f19bf4ddfe2ec609e313e44edfe3ce20d71162f4cdfe12f22bce91bfc79e478dd3d7f8656836743f3a0d030455832ac14661e330b058342c17863a7e933fc7ea42e813a7f861c8b77c78fd327f86008d6fc17e13c7f855682d8c1b8616c30f7187c4c447e2d3f1bdf894fc13e137bf860082fc4757e29bf0b37835c43ce217411adfc58841762325116794a6fe1802325f05b88796c2e8209eb135fc588459e53abf85f885d8c11d61eeb0675827ac1af60d470f2d87e9c2e263b3f0b3787b3412e23d690b964ecfe17e21e7105c28262414921e24969fc2ab42be2253f85cd8216c19d61deb0663830ec747e1dec9b1fc7b342fca0bf49d1fc7cf42c320ca918ce488fe18021763063787d7c2ee209f105cd833ac1b761efb04c382e9c2e261ecd05c282fd418f21fa1060a4b77e2c2a3fd69aefc5d8c2ef617470fd3878945e22172c9f6fc57c45dbf325f04f84db7e3f3a0a5d19bd8837a55bf1fb106614cb7e18020bf104c487dc41762099b1f9585d0251bf31c104b14c37e72c223da906fc7ffc172e3d87066f4dd7e155a0b9b062d833ac2fd60cc706d38d63a5abf0aad047582fac19d617eb055387b1c6b1d3e5f865685ccc630e1f330fce881a254bf1e711ab74c97e18020bf105b88f5ba58bf356f0ba04d17e18020bf10bb18e47c2c6a219f0ba0859c416e209890b24829242e5a1e251ecfc5b4c3f992d9f9f8885cb26b3f0c5b124f85fac3c7a0da704b14867e17e217630af8827c43f620bb104c48332415921e250b968d27e3f260b4c924fc2ab417360c5b067585fac198e0da70ef682cf412c53b1f8656831ac2cd60a330699822ac1456396d06814e47e17e22f591ba74c47e155a08eb05f5833ac2fd60aa70f638d1a412c5321f8400832b416c617630636820ac18560a2b0519878cc1a6609b30545822ac3e96164b0b3582c0c1a061ee30b49879f411fa1e51056287c4c132a0831058285c4c19421ed30ba687b5245df1e351e8e4f3be3d4e238f0f1e8258a49df0c0105f882e9c3f4e0c670675827ac2fd60b9b0f758356c2be209f11eb7c5d0412e2356f85d8826224adf38d905f44e5be3be20c0512808790c3e721f05049c899be13620a089d37c2fc414b62b091008489be3ca209d49e37c2f0c579d2c6f9fd782fc268df1fb10bb282ea42be20d2119f885e6a7f5f08eb0f75833ac13d60b9b0f2d857c413e217b104b8826226b5f1f6905b885f9413e2086105cd833ac10352eaf840083584162a1715056a827042fa122af8400877c43ffe0b310f98822c43fe208d7065b85adc1b6e08770b0082c042fe223f7049b8a8bc645e0a790656898bc579e1f9d068182aac1a661fab155b498be676e237105314a8be2e1a0b569917cf73c58020ba7067582e6c16ae09f104bc8af3c5f9e3fcf9ecd8298a5f9f0bc306e18775c2ee21f3695e7cb6dc16c533cf86e187b0c542d3dcf86568c63c1a0608ab055587aac14660d330f9985d2c3f96082b063585acc3f561fb306368ad3c16ae0a6306bc879e42ec21dd71087820c25e9f0b710ba04dd3e2be229110b2488642569f0cad05b18297416ae16c30f7187c4c1b861fff0f9b85b343baa0c5105a88275c689e09eb0fcd827c42ee20bc30eeb4d13e17e217630f2d82b6c2ef6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb630bb187ffc3cc6096305c18330c13c61f130622836642bd208bd066f8da54d94235ad0f7187f0c19fa1e5338848fa6c18da0d3305d2829cc2ee617cb050485e34ea121f48a2c4c5d8c106a52f104f187c4ca8120d9d36448c7041802096305538269c1b4e0ceb0ef585fac11d61e9b052d830ec18b6174104f8835c464be5c89bf9082862d9130c010fff82b0c1a46092304b7859e4be121741047582bac19d616eb05cd8266ca6c15f0985909b82413d61e7b062283664a61209f1042d8316c3bd617eb3e3854c2618e20b633b049c4241a660aab0b358b372ea130bb50b6587b2c14661e330619895642f1630deb884c5bcc1116249ab084c77c417660a733230578268c120b62b704c20ec9c131ea736385d82616c65a091c6c9182612663b7b18c35682610021df1128c83604155217e915cc827cc14120d3306a882ecc106154098556877b4128655f12df888b8410a625c905338599c3cce0ceb0b75827ac14b61f270bcd8b2048fe309f1192f85a8ab7e30c0105538369c19d617eb047587c9c18b6174104f882dc41ae216a2aaf8c3004155a1fff11c78dd7c5abe1e6304f5827c42e8209a70f3382dc42f421deb12e88214c2c7e1ffb063e82474152a0b031f568337aa5e30c01055685d8c3ffe7b7105698234caae26d7104f88337c623e174105d085e849ee21ded059e8258c134e1deb061d828629ee31e3d04b182774154e0ceb06e35edc6155a17630b899e5c4174e1fa70536833ac13d60927133c5b5c63ffe1f85146887abaaae30c5b3c3885fac1b4d7971860085d8c2e260ba70bd387e9c19d616eb04f582e6c114e1eeb164088e3c13e22f4f0b515e9c62be25a7185cd8216c18b60ceb0ef585fac198e7c71861d8369cd8e30aad18e08dfdc12c60a190b6e877b2f0e3176304698a37ad0e343110af882e6c2f361f9b042d833ac2dd609eb0ef5823ac2c760cc705d387fac2eb60b3b057d87f1c2cce177b0ffd8789412f20801065687ffcfd6216290f14824a41a520ae70fab8343c109e0a4f06a78e5cafd637ab136289ed42dd630aad0bb187ff43d320c990bc9898e2f5636d6105ea8276410020cad325883494164a1725048b830dc11de085f0f2f99f42c9630cad05b191cc43e060a830b2b87edc53561663063e82eac3f560a330699830cc176652d10b1751cc6b6624530bd98cc29c16055b31850f9f4c41a9243310af785e44159d43319d9588de2fa6317630f26859342e261f85058c900c4159d45318400877c4195a0b63261887af4137a1f9704db8ca245bbe08ab0f5582b7c14661f330b1a830cc10e6174b0fd985f7c14120d510fe88275410620b112688530c6195a17632418879342e260c53150b85ab4dfc148319aef87c4ca06357e139b0580c6156a08b4a018c2fc4155a1ffd0f2687924b1a22639064c59f462ec66ed1054f9f7443c9a1713062989aac18fa58d10f675f7463be20d491aef824443e26250b05049c74418fa085305c1907442cc571d185818795451e20caaa0e8c7eac1a660bb322305bb462c6a164d044f835246bbe091506aa87c4c7596337b05c18a2eaa5a308010600963441a92091104c885d0416420d810618833041582285cac68c2fc42ec61e4d0f2485c4c3d321f85058c5fd4672c23bdaafa8d29445cf56f51865682d8c10560c6b0bb58a1c418d97b518fff85afc137e16b7040f85e7c13b20cad0bb187ffca4a20bab0fd5828cc1a66082b055582c0c1a0656510b56859f4542e0bdf04178314c2f2217133b28c35341a9156518bb187ffce6c22ba10f89882443d5d4a5184218290ce6c152518b318298c14865720be28c7eac1a663b9cb628c7ffc17aa6d610b5f826fc172e16b7040f85e7c146a0cdf04ec926442faa0bdf040083004155a164306d88598c17560a3306199f6441b021ded05908c6e487230d650ba05f64610020c010556825943d2a171d06d8836041642174106c883482932316430600877c4155a1fff0b3182eac2f561fab0519878cc1a660c3304398582c10560d0b0f6582f2c3e56168b05049ac4417da1ded18dc85a9481220bb50b468352414427d11047283014172a178ca048c200418021fff0bb2879942e820bdf0590859f41b0209a913785ac46195a0c6d3e88830145e123bb0a188c5ac4ea217d11849c830e43e0a0ac4a688c32841b0175118400832b4b022097922089f844a0220d250f92944462c8661118b318f94413697e11865682d8c3ffe1f03064182a0c11c616630bd587eac3c660d33068587b2c17960aab049c826d43d6a0b450bc68215418aa0b02a208c590c45161662ac08c2004195a162906948ff0aa023083504bc99f84efc209d937f0c8abcae423fcebbf0c2764afc30c43173d59f863be20b630b7c827e42c862a4aa5f0c7c6c2e76177b0518832643cb21e24aef0c78cc16d56de18ef882d8cfdc20d030455828cc10e60c6b0bb58282483421ee2a8f0c340cde4229f104555fb8646760b62af70c30042ec615f105cd85e6c3f360ceb0b75827ac11d6081b0b1d8291c174e175b0bbd85d1c16321e250fc2879642cb217130f268ddfc1a9209910ba085f9416e20860a070c2fc4149216050af88346417360ceb0b1d59d8664fe0870a3b0c7cf44e117b618bb185d1c3f4e39110b965cd8652f62bcea9b0c7dc413e163618600835c41742175906225b5862ec60b9b0fcd88f0419d609eb0b6982e9c5065696185f885dec11f609eb0bf587e6c118e266aaf30c2fc414920949151c5d98617e25c6104f58d77c2c920c4d0af885e6c18b616eb0bf58349c1b4e2f2aae30c7e6c164e1ea70af8950843cc564618504911861aa21fd0bc30c2fc4bf4209eb0fcd827c419920ac90f128e9e42e595fa185f885dec2e8e1e250f6485cb2cf430bf11b889968413d61f9b1af5827c419921e2505bd823ec2dd617eb0bc38231c169a172cb2d0c5d8c2ef61fa71b855668617e2238f1baf827ac2be216491aef506862d0a44a0bf50c2e9ca24217a6b750c2fc4154e1ea706d3833ac13d617eb04758296c148e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbfd227cc5d64188a0a392c005a3e64c3648f992e882d0c12e950f98ffe85e442d220b34bfbcc5f94156a4798b7bcc2d943bd94f79860082fc4155a17630fff82dc42ee217411277823ac15d61eeb163785c4c19d616eb04f587c4c2e360b9b0b6d85f6c19f61dfb0f038351c2f8e09270533859ec140e15f106228592418926fb905068337c84f21ded0f9e85864193a169d0429509e611d23580be3cc2d8c80f21fa305d587eac14660d3306359b4e415561ee30f298340ae0f30b031fa38cbc41955407985b18270c763e1ee2b7dcc5cb45222174d067a82f54dd72163524dc56ee6195a0b630f818220c3f4553b98400832b416c60b250b92823bc10be1e5f116585b52cb730aad12e882a541a3a091d1d65526e6c37225d128dcc7cf4152961b98556877b411ca0d3d054a5bae6b6724ab9355c91ae4141a089ea35cd6ae413b272b8ad5cc2834151d6ab9850687b7a95730a0d0f775cae6155a4f390ef68230c75960c7d0581822ac19560a330f199b4e41a5648b915288a86a91731ffd35b487df497c20ca905068fd1c10ca175ea79cc2fb44ba25939359c9ada412b20a30ad9cc283415bd6b3985569b4e4146608ab0581831f47596169d0ff45b4e6195a0b630415831ac18da1ee3067e9bd42b2730d7d1f145a4e6155a1763356c8234c3bda0bed271c5f8e618020d7b12c085dea9c730c010bb195f6413e20b9b0fcd833ac13d608eb04438261c2ef617470ba0878943f0a16d30afa82fd4116a17e5341c831342e5968398fff85afc137e0b970b5b8213c103e179f0f578337c2db22cd0abecc300417e20cad0fff82dc42ee2174104758b1bc19d650d905cd835ec1a8e0cf50af8878942c921f850b9687abc2d7e09bf04278207c2f3e096f0b6c825e42c8615fd041a8f66c1a061fa3045582f0c46a16ad9860082fc43ffe0b233dac94364102a0be50ba0823ac19d60b9b06a3857c413e21649067a85cb4e1b30a0d066f543661802176323cc833ac17360d7b04f88789416e216d3222c85d02f6b30c010bb185ec458de15f10ba082e6c3f360b71040a833ac13d609870bbd8fc4417e94559860082ab42ec61fff253485afc137e0b970b5b8213c103e179f04ec945a48ed2499936cc9fe64c0b209e30b118258c3cc60d1d0ef69788416ba1e250b69911642e820b711b075116615d615eb163785bac3bd60d8705438eb22c0b360a931cc8a37aff330c0105538369c19d617eb04758316c430147998600823ac110e09870ba0822d416e21df4b1ccc2ab412465bf12f0c877b2db330cc70b6387b1c19d609eb0bf582e6c3cb60beb1f6f526663ffe163f380c982a43e264b1906ce9ea64134e1deb0ffa8337c3c7a4a28bd4cc7ffc3fea0cdf0f1e8258c15860d2304b7859e499326e69042d5326613e20c713b9482c84106a08010af4928a43bd6097b0fbd87894160a0c4506cc9c424bc120d3306c082ecc14e6610918108230458514b19860082ab43ffe4e192f0c877b4198e0ac70f63833ac2dd617eb05cd8229c17d609f10ba0835c42d461ff504b1822f419bd5e1984a198f243cc54e19860082ab43ffe0aa70b538269cb7e20ceb0b75877ac6ebe2d5f06638599c3ff609f10ba0877b44ba217a104a18214c3fea091d054a8337ae0330c01055685d8c3ffe09e324f482a9c3d4e09a706d3833ac13d61deb0bf5823ac198e177b061d8316c2e821e2504f882e842f4208d3056987fd419be4f710ef682cf4143149e9b7b483004155a17630fff943a42be209f10bd887fd419be4ce9059e8258c1ac608d30f1182a743c4a77290bbd85e8413d617fb054a533a6155a17630ef68331c19d60d7b049387894198608d30f31543a62ec61f9b1baf827ac11a62890b7b4c7ffc144609630f1e87fd419bd476985f885924f4e15b6993f4832b2d6d30c010ffe82cd4160e1f070675877ac11d60a470fa385d0477d6172cb2b4c27ac5901456984008e3641b020aa90bf4525a6d0e24a693164545a6176215f1062d85fac1b4e4e68b734c77ac94514e6985d8857c41736085b0675877ac198e0c3b3638529a618027ea905c082ec42be20b9b0bcd87e6c18b60ceb0b75827ac2fd6091b05238331c174e175b0b3387c6c2ef617070ba38369c3c4a6d6126d482fc42ec609e328e48288c3f0a35df1acf879242c9a6da904e8828c2db531ffd059a536a6155a17630b89879341a92284924d4946a43bd949a984a188b8410a551a99bbf8248c6b3e2ac8bf54c5d8ccf9266a904f19472414467660b354df0a4fa5260a90f2698aa2d5531f4d379052aa62e82172d1df0823aac55364a905b88af84127a4a290b96877ac128e1fccb254c30042e8278a9847582fac19d617eb0bed82a9c819160a98bb19edc42e2617b105d38a83c2be17729860085d047ae21f70a394c77c416c60873063585dac14121ee30f828333457757d29860085d8c13e20b9b0fcd8316c19d609eb0bf5823ac110e0987052382e9c2e8e0da70ba085c4c3c9a172d0fe68248cb4521e6306a1822d2b4530923040a877d294530c010af5830ec2e8216e9050c5f0a6155a1ded3cb88331c158e16c70f638793419d616eb04f585fac17360d470b238796c17d615f12e50827c29f930cad05d6887b415bd67c98556829b4a392797104a187934c7926ea10f3158f26b7e222e104298972414ce16670f33833ac2dd609eb052d87c9c2f367ec123f8857c2a3930bf10bb18278cb34208d30fa9878942ef608fb04f585fac3f3608c70af8859242e5972c9841d85b1c9c1162c98fff85afc137e0b970b5b8213c103e179f04ec98324f1931e252c64c35ec2ef60ceb04f58331cdc1160c985829fd2281931ec736385fd2618020bf10fff9e9c42d620bb10b2485ec48b120cc7056385b1c3d8e0ceb0b75827ac2fd60b9b049382a9c2cf608a70f2d82fac13e2174106388c97c16420d710b1f825bc2cf20835055685d8c94920a6d3d248234c4b1d7a49bdb885a8c128655f0a524c5d8ca8920ac3046985a8cf6e20c4506ce87c4c1b325308aa24c77c4195a) (ReplayFast.packedGroup 6 0x175f269acecacea6b09792928554d6136e6634b29ac30047c360cad3f1a821b43f6e1edf05d78f8142f4a3bf4bf1ad28d49f9266351f73822bc12f238ecb31ac20043be20b3104589a8d612f23d36a51ac2004195a16290f14824a41a521f57052789672986b0d8f0faf82fbc1a7e1f3716ef5e0d692d24559318a9cc54ffaa5035a01a828343ebd403586068b2e2ffab080d06c787a7c17de0d3f04ec820d417e25dd50b24857c417361f9b0675827ac174e177b37aa5775617e20aad0bb187ff491aa16352a6a93d543c4a0d7b05bd85dec11f60ceb0b75827ac2fd61e9b052d858ec11760a47059d87f1c3f3608c73f60857c413e2172d0fb8831243f9a0cd304f18be74b92954d58bb182e9cfd420ceb06bd8351c5b3d48d5b4b0822b43c4a0d470582833ac174e7754b7aac78949eab0b053baac300417e24c950af8827c4176216490bd883124d62a5b1528ca9dca4164217a12aaa820342d2d55558bb199e543f0a17130f8982034195a0aad0b378590c3cf27c790b5682fb4e0aa15df0b1a883a4522238510456827ac1a8e0b4706cd85fec2d8e0b27067585bac2d2a1ded0461858ec1176166704ae8a9441a3258a0b82ac200410ca167d2db482c0c1b020cab04d4878cc1a563f46b3cac20342cde0aaf0b21879e4481275953b4a8577c3e260c653e3c859f413523c4abacac2ab42c6a291104f585fec2d8e1695064a82c744e1151958bb18b204170a09eb0b898791c2e8e377ebb4ac2ab42ec61ffd0b8985b4c2e5a0d4705a3833ac2dd6163b059d87f1cb92b0b19171c92c52992b0bf10bb182e6c2f361f9b36b0833ac2dd609eb0b1a858ec148e0b3b0fe385d1c6efe17131aef87e143c920b19375892c52b62b080d0f1f5ac56101a1f36a58ac20342f9d73158fff820342c7d63158fff9b664fb0a612505b885dc4f0ca64e50f1282c14d02a16bf04df82e5c2d6e084f040f85e7c12de1e793b0a93194e1b17615855687ffc176215f10bcd8216c2dd61deb0ff587fec13b249e505ea85f54146a0bdf066f835941b2231b90f4a8deb41a4168158bb199794176215f10bcd87e6c2dd609eb0bad87a1c2e8e6de525f287934189a171304699fe9297cb0c0106a485cb414420af50fba829d4ff496de58bb199294e24a08d30b89597962ec66939240285c4c3c9a4504a4f2c5d8c176215f105cd85e6c10b60ceb0b75877ac14f6175b0f438599c18761ffb21728311411a664a5055a9239285cb17630fff87e142e2670d924729ae14ba8964e58bbd9f8e413d60bb10fcd857c291cb17630fff82c1498ca1f4105d8857c41736179b067585bac14f6088704c38259c2eb60b3b045a9b9943d5e1f850b8987c4ccaca0bdf06a6836441a9165658fff820bc2ec6099106a485e4c13320ca90b219f1e410ca167d383c5b996155a176306cc89024188a0c53046985b4c3dea0be50ef682fb47b366ca5190f87e0c17861fa2a632c5d8cd2726b050b899561490097865858385c1c19d609eb04758296c3f36325f0af85fe965206163528d285d8c3ffa1713240287934176215f10bcd87e6c10b616eb04f5877ac2eb61fc706938599c2e8e1ffb06a485cb413220cf532dc87df411860852a8d2c5d8c13c61f85349c82ec42be20b9b0fcd8216c19d609eb0ef58576c110e09871aef830ec6d920be50f8a827a414316ca585b187b8c61e22ff2aa52ca0242e5d64a585f885d8c864a09e30fc29a4e4176215f105cd85e6c3f360ceb0b75827ac2c760b3b0fe382c64d07235df0f2485934dd620a0d06e758c9610860992a192c5d8c3ffe1713240282ec42be2179b0fcd85bac13d6175b0b839c364e24b6d610f2688f22c24b17630ffe827c41736179b0fcd8216c19d616eb04f5877ac1236163b045d85aec14f6088704c38291c3e4e175b0f438599c2ef617070ba3830ec3ff61e2505829ed14dac20bd53b6296f142e2648050f2682ec41a920d91044890f1416695bc58bb18278c2da635df0afa83134116943c5860082ab42ec6171324028793417020bb10b6883524144209910610834649d8a65b9054a877b42eba095d227c53b163e2a1618bb62c3004155a17630ffe82b0c11a617130f89879342e5a174d047a9631417620d4906c88224414420b35054a996e44fe558c5ae8282ab495725b39355c9e014155a0a6d0651826148e8a16d92ba2c57f4a3c20b62a3a2c2834115d7b458fff85afc137e0b970b5b8213c103e179f34a29c362ba8b0c01055685d8c2e26480504a68352491f20c2112445a516848a5145349c92012a28b176305d89b91417ea16d30be65b916155a176305f2877b4b48a16d33018857d2b48b17630b8985f342bea08b504a6923e2848b17630fff82b0c11a617130f899561417626b85045a95e141a920d4d05ef9de1417ca0ca30bea9b784130a16d90f575de162f9a09f4abc2c300418422ad10ff4826e419456b8585568253491f217650ef682f94e4097d8585d3893bc19d60b713ac2c2e6c13e15585860082ab43ffa508504f882e6c2f361f9b042d833ac2dd609eb0ef5823ac10360a7b04438261c148e1e870b8387fec2e8217e50be6827d4116a17b104a6923e43bda1f2306ae85b74188a0a950b4a8218411a21e650b9a5421618020b710bb885d0411d60aeb067585bac2fb6167b04538311484f20ca2b582c300414ce1667067585bac11d6179b10c0574163c9a52052282827c42f3631cb34825141618020b71057a92aa2d20b0c01055682e6c2f36085b36b0833ac2dd61deb0b1a823ac15f61ffb0ba085f94cb721ded04729c8161aba0a94a902c2ab42f6215f10bcd8216c2dd61deb0f438599c187648f93c02c77b41aba16dd050c520161802176327bc827c41736179b0fcd8216c19d616eb04f5877ac11d6163b045d85aec14f60c07051382e9c2eb61edb048387a1c2cce1f1b0b83830ec2e8217130fff9fde4e1b20c01055687ff43c9a6d61257c835242f624799040a836843bda0a3112e8964e416694af9860082fc43ffa0c49287c83464d1f24799040a836843f42))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1762a3cec2fc42ec6699d2b0e9e63413120a5b0b2d8356c19d616eb0bf5835ec1a8e1647063387894f33b1f852e168d7b2d33b0bf1055685d8c3ffa709d05648332411924c9d365685cb41a8e0b47067585bac2c7608bb051387eec1a320d59068287d6419ba09e305fe53276155a17630ffe87894cf420d7b04f1833ac2c7628aab84ec300417e21ffd04c48296c2cb6095b067585bac3bd617db06bd82e1c1a8e0d1b04cd832ec2cf616470b13824ec1a32691d0f12826143f0a1f710f5098d8484f20bfcb48ec5d8c2d8a628d20da8ed242e59411d84ec9a634d99a78ad0b629e074e759561d8bb19c8746bd6541d04f587e4c10f60d04b90ec2fc413120a5b0b2d833ac2dd617bb06a38591ca359541d85f882b2467ee35eabc0ec2fc43c0a536d0fd8997b4bfda09891af5827acf6c15fed860082ab414b61e5b04ad833ac13d61deb0efd85a1c124e1eeb064385b1c2e820cb50bd09ebd4152a0c75068e87d0acbdb0c0105f885d8c105a1fb526768262414b6165b0f2d8356c19d616eb04f585fac3bf6162704538359c3dd62c81063385d042e2617a13db682a543da62c510551533b618020aad0f38859c46bd6174104f5823ac15d61e2705b38c22c19d616eb0efd8229cf6da1ed3055182b7458a20a94bdb6c2ab43ffa17fd1628823741529536d860082fc4155a1ffd353698a34170e17870fc38211c19d616eb04f5877ac14b6163b0f7d82fec2d361e1b0f9d8309c13120b1904388a3ac2ce216210f1093eb2d4db0c0105f882ab43ffa47ad0564859c4f6c2172d04f58351c168e1eeb0afd85fec19d616eb0ba0858ec16761fc70410858843c420b1927d6c5a642efa0a6d048e97c328f5b0bf104c48296c19d60c9b33b05ceb617e217632f568262414b6165b067585bac2f760b8706a38591ca35a628d0b9687f3413c60d04a8d6c5d8c1a0a09e304268d722bd5b0bf10564859c4d55a35eb04f5821ec2e8e25ed06825aab618026cad0b968351c2e8e0ceb04f5823acae596cad8bb187e4cc51a0d05062385fac18f578ad860082fc45ed6672d0f12835ec2ef60ceb04f5823ac14b609890b3895cb64d7e1740b396c2fc42ec60b0506648262414b6165b04ad8356c19d616eb0ef585fac18360c9b06a385f1c2c8e093b063382c64b85a172d0b469ddd4185e0acf33b0821342e260c5305e9968b4180a4e0d05e7568b6f85a4e0d0f3e82c0c19561e3305b598c92f85b09793506570b67b3e1762b616c2fc42ec60b9b0bcd87e6c10b60ceb0b75827ac3bd608eb048d8296c11b6163b045d85aec1b761efb04438261c198e0a270f9382e9c12ce0a1b059d87eec3d0e178704e387f1c1a4e177b0ba3830ec3ff6098905a49bd34196a09d92b6699e843c4a78610bc285e4c163240f5296655b363ff216c5216698a342e5a7b611e8d87814a59b15e726669c132859b498d34c695334d99b0ae72666c343c17a64a34aa66c77c4e09a0c090fcb8325c17a6520d0af39183461167b61062985a34e6196f4d860082ab42ec6097104e685cb4d89a798d0426880742e263a6f37268b6542e821fb10bb29a5343bda2e3b136882144e29a0d1d0b0c5a53658a20be5054a5c536155a1ded171d821a411321f3d04ce5b93618020aad058c87b441702363f0bf287e44164609f50ef685ed4152a171d048e85a641a096c4d8bb1822d49a42628d05a6827d43c4a09e305f2921361b0a0ca2b826c32d413b20ab53bc69fe362f0a3d1b0f1293e36c51a172cbbc6c5d8c1632698d2ec699e843c4a786106c285e4c81ea0c2f3746879e4199d5d8d865682d8cc51a172d0ba6936d412f26e8cbcc6d9e84109a7860b4c6c2f4ca949498d8bb185e147a362d950f1285cb43f26668cb746d4bd43ff216c52b7a96a32cd1b0c010ba087ec491195a8d85e990a34c51a7b610f0299dd2c51b349f0bb150a36180217632906918342e267b610629837342d1a6f0d16ca85d04911b17650f3a87d0c155a0a6d068e97c36142a0a94b786da434e61a0caf25fa857f416a21e7117668272416421ed0b986c2ab49c1a1e7d0581822ac19560a330f1982dac13260b8311c5879d41b3a6f78b486c2d8cd41a5e0d0f71831ac14660a8b0562578363cfa397105815383616c61ee306358addc5e35460d8bb182e4c3f261674b506c32bc2bfa397106815483618020aad0bb187ec4147217410b38997d41a0a09e30f8982e4c3f2634250b96831d42e9a3d1b05b2877b41b3a57f52efa94fd42bbd57f585b192fd45e361ee3044282a14125d4bf5853785c14195d53f5aefa829bc195e17c32ba2577d616c62f1b0f718db2cfdc26f20b2fac30043ffa1e0518458c9ccf6c20dcd05688368413421fb5054a82ee458a20aa31a7f55bd617de15ef05e997ed2f5eb0aad0bb28225416ca72f5a514877b2a5eb176333d087894f0c21f1306c285e142f260b19207a943d417de15ef0fd782f4c101a4f74a87ad2c5417a65030a07ac3004dd620a99061087e429eeb3b2b1ebc5ddd6dd622eb90fc859dd6962a2aaaa3bac2fc42c120d8905e9985d296eb0aad048e832742c3163758af885e6c3f3616eb04f585d6c2e8e32a306a4595d672c22c28a2bac32b48ad2256f1c6c879a42fd216a90636585d617e217633c1a85b14149209490b028241481c215f105cd87e6c19d609eb048d822ec174e17470b899c6d413b208350b179ded43ffe0d0f04778207c143e5e611951858d412f20bef0af797ed67656164304068598aef6b0cad05b185d8cd36a5e61195185cb41a6a174d0669906d4a94a15e7251a996d49b6b16bd04de8cd04135d65b5a58a85b5c12f259b59ecd94942d36b1fff0417526d63c6a0930b8dac7ffcfd6a32a30417506d67c360c00bf5ac7ffc105e1df10bb1979842e5a0bd50669940d4fe6a16d90f2287d14159e162f0be7830bc2bce16d704678fdcc2c860b590bb4828242cc60a690667829c4175617c3132887ae2fe6b08010ef887b3cb66a08810640830242cae3fd70f8b56cd6986a0acf329a824d42c5e080f2a9a8fb9c15be) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x921060c5d58e17e260630bb15958e17c24962a2b1c26242ce21740acb1c7f942e816963b9319258e17e22f591a2c9718c2be209f104f58796c2e8e29110f96859248cc70ac904c45e98e17ca17e50ef687d942e817263a13183002a4c71f2d0b268ac2284c70ce104f085d02b8c716c70f539be8a98c70bf10bb18331c2d8e0ceb04f58351c3cb61fa7148887cb4c0c7164d05268e44413115fa38411831b2df470aad35d18f3bc1ac616950f4a82b74153a1decb5d1cd1a415594ba386568298c2cc60dc319c450e8e3bda09430b895768e101a1ef6b6d1cc54473954da3a81a88112eb470c01055682ba419d279a3933f877b2b3474c83041a9068a9347097104f89a88c173561a3910e82fc283470bd3055a96c8abd470b030681879f4fdc176a385b1822ac19560a330f19831ac16d61ee30f3e98c92a5473741060058a8e10020cad05b183494164a08ef042f8227c122a337b05c587e2c10960a33069982ccc18d60aab04358b44abe475c2d0f125bc8e1ade3d790f1f5dc8e7a36172cab91c276454da2eaf06815ec8ebcfa0800ad91c32b416c65e83289187eb410da1f0304418595c3dbe6ab90bd182eac10d60a330599830cc109609d932508a9b2a24708010656825e4b44616290f14824a41a520ae706878293cb5723972ad11c276484456a2386759910a94471ec317b85c88e16920988a911c7c8411421eb8a111c2004195a0b63222192f0ca06a47c3069282c9410be089f0f4f824547ada0b8b042582c0c14660b330635821ac2cc60a630449895ca8f874c3527e496f0e679e3fceb5e1c79f4e6c14bc3860082ab42ec66d993ec29130c43223b0b1545827ac3f36083b0af8827c42ee20b71192f85d0414b608210b10833ac1a760d47045687cb43d9a17130f8987e4c2f261e2504cc830bc160a15e70f679930c18de164312689f1e4a9870bed0ef65930e141a3ee6a261c200418020bf106569910c19d60b9b0bed8781c170e0d470af8827c42d6209710bb882dc41312165b0f2d8256c2dd609eb0ef5827ec1b0e1eeb06438581c2e8208b50410878842c426143069287c94113e0a0d28885850ee8865b39050682ab418de16431ecd87e8c158609c305e19f10c49a21ded060a92dd47c52082d0f7a5f10e16c65bdd0baf87c4c4fb5744396ef82b7cb3696443b7c182fc288870bf1060b823bc143e1eef255c9ce0caf0609f105cd833acdf070a5b046d98e0c1311578385f8825c413120a5b067582e6ca70615f0b9c1c9654986953838b5899f82c7070c010556825c4139a09f1269082e6c19d61efb04438261c3e4e08b504fa82b7483060da1060a5060e13923d61242657a0e10021df10b4087a04166208b10404826dc3f6e0937050698a0c3e8a6634b141cf4dc168a16430b31881745c954c838400877c4f9fa16810f4082024136e1fb705e9825e4106a0ab50ae8827647b365b0330de858d4166e5a030eeb8a404e6055b038f9b9ac54679e0a62b981c2fc4db327d850bb8827c41736179b0fcd8216c19d616eb04f5877ac11d6091b052d8236c2c76088704c387c9c12ce0a1b059d87eec2f0e09c70bbd85d1cf7f95a0385f8927f4db327d8535fe827c41736179b0fcd8216c19d616eb04f5877ac11d6091b052d8236c2c76088704c387c9c12ce0a1b059d87eec2f0e09c70bbd85d1c18767bfd8ffd9bd3413116bfd85f882d8c12e20989052d833ac170e0d472dee87c4cfdc20d030b21822ac3f460a3304e18a02a93fb1f37358a8f5e2a3fb0b9b0bcd8216c19d616eb0ef5823ac3df6088704c38331c3e4e1e8704e38349c18761ffb37a6832d4cd197cfd865682d8c9a7a1fad043687c0c11060c83054182b8c2cae1ead05e9820d4c4fa09d9233e858d412f2080105f896ee4175617ab0fd5821ac14661e33069982ccc186608f3068582ecc155615f30681823f42bfa0baf355e858bc867a6e7d04f58796c1312798d0ffc979f678561e38b73ec2ab4107616c71679909e47c95467d90c8827ac3dd61f9b0bfd857c4bc7a09f0b13ec25e413b208010ef896ee4175617ab0fd5821ac14661e33069982ccc1866087306b985c2c11e60d0b0f6582ecc155615f3068182c0c11fa15fd05d79aaf4867a5abd069f986f42c6a083f34de826c41b620a0912ac836043e0a08310f9082ae2d37b2b6d049c82c44100a6108b0dec300443222a8b04f58366c3f3615fb0bfd857c413e27abda91e8bd3ab57b080d325e5aaf62ede290104c285da43fd2268104f5878ec1576177b05ac8fb443c4964bda19e9dcf4107e163510c8827ac3dd6169b06cd87e6c2bf617fb0af89c8f413e1773d8ef894cf413620db10504895643e0a08cd053887d22a67b2b6d0632826d2867b080112b78e3642cd236e8a69ed10f4432209eb0f7585a6c1b361f9b0afd85fec2be209f12f1e9c8f2827b166f3f1ec20347ad95e3d860082fc43f6235eb0ba0826242f420a5b064a833ac3f6a2ecab91ec21c4a47b0c0105c08788463720c95050a825c42ee2325f1cc5888e2887b0c0105f882f542c6a0d353616857c413e24bdd04b882dc413121e5b3beec27ac3dd667dd993f85d028fbb1ee304e187e8ab7bb176305a68d28a97bb411d23ce9557485ba2f6b2b6e8300417e217632bae833242ce267a13c30878942f260d7b05bd833ac2dd608eb050d82a6c2e8228eb0b1082662adbb0bf10f388261442e17add8400832b41a4a1f250f4f8590c101a6110a16ec5b1418020bf12fae95d74159216713eae833ac11d60a5b0ba08588459e609eb0bbd87e1c2e8e219eafaec2fc43ce217691df982622aebb0c0105f88262414b6165b067585bac1936099b043882e043ee17d5d85c38351c9f196d5d85f782f4c101a67e0aaaec30043f626a5d0b38950742e821fb5047582bac17d60ceb0b7585fac2fb61dfb04fd87b1c155a42790ef682854a3716a5d860082fc413120a5b0b2d8796c12b60d5b067585bac13d61deb0bf585f6c1af60d4704cd832ec2c8e1eeb1640824ec18ce17413f9087a84cf3a31d10f1259e76f33a) (ReplayFast.packedGroup 6 0x470b37455062e10e6250b05198e82add171df105b1823dc17a6508b2c458227c1a2a0b8b0bc587e2c66f60a330f19834cc10e60c6b0f6582ecc15560c3104189822c1605588bb931858d43dd609eb21855422e9c160a9eb045c7bf41aa21ee3050482a4c11260b8906da55c2e17e21e5b2ac951c2e8a160a9f3285830042c6a430b04f587baca8e5430b8f2d85d1c3f4e711314885342efd660b51117985d2aca170a3d044f5142e9c16790b8bec87b3ab2170a3d3485d6c4ccd25490b97409c42e13d6510b8bfd9b82ac2173d6d05815042e16c60ac51f048b542dc17469316795382e91e60c613af987a8cbbe616150af49882c1a961e33055985d82c4171ecf3605828cc19661760b605c21cc2e967eb30b97877c417e26e7d04f58796c3c760abb0bbd85d1c3c4e6bf3050482d241aa209890f6a858142e9a1e250fc29e04ad7e70bf106c485c44131216550bc285a34ee455df3844f828f4cd2608f6baf9c5fd493e6089f047b878343d3e0a3d1a35527ce3be2160d0f4f98bccd9e60c6b0535825ac14661e330f998252c3e9616732979828241aa208cd0f6a54bce2e224d92b179c7a343f064c731ec485ad2d9e70b630f7187b0c3e9a53b90bba8232c1a660dcab479c5c34113d48f3ac3987b3c9ee617f52fb985c3411ed5f73844f828f4d5654f73adb98227c12f20a3d2839888a41a295b738600877c4b8e60a3304d98252c10620c3106a882d442e22172f0504831cc3c661f4b28b9827ac3dd65473373e545ce17e20b630bb18796c2ef61fa7393987b8c3e261e7d0b89829543f0a168d343987892e4e70b63062987d8cf026174d29dc571ce10e609792839531ce3cfa1e8d052a551ce15c215e10ba0511ce3d320c7d0481561ce81661df0b439ded842c0a0988b839d884c432150738ef895ccc3be20b6304d9836cc2f660a330f1982ccc2e960c6b06a587a2c419255b3050485c442caa1f8905c682b143dc60d5329dc556ce3be20b6306a894e4c3daa1e7d0ba4829543d260ac4b0d9c20a483672ae934b15face16a215fd04ea5bace10021df10418830c41622171110ac5eace1a1e08ef26995aace10020cad3c5983494164a08ef0b8a82e2c14660c6b10648276416c6433314445e2ce9a661f57068782764f6661df11064902ce18d6096b051987ccc136616732b99c30c4106247338b888b322f6671ea505b185c5449e20b8b19bd879f45595433399878cdeafa670b9b06ad9174ada67174d3c09534ceefa60bd704ec914caca6717d90567514ceb466167d04d2984cc72c20bd31ac4830cac26708010b8a82e2c3f160a330699830cc176666338618820c416223ea8ad19c32b4e8663961061985ccc14661f330455878ac18da0bd310cd5d0ce12f20bd332c9832b417161f8b0425828cc1a660b33041582aac10d60c6d13d88340a9fa724c916005df4e10021df125a991f4e166208b13c7156f4e3dea099eb5e9c21cc18d6176b246954f4e18027213055650f4e2cfa6bc2bee9c7da42e815dd38ffe92dd42ef94dd38ffe835643eb208e905fe5174e1a1a4712bce9c2fc42ec61df905fc87892e3a70c0105f8827c42be2219f370957b4e2ed27ae2b769d184cf15277e330a955b4e17e21e5b0f1d82aec2ef61f870f2385d1c3c4e54d3366982624b9a717851e8d5b34e17e216090b0297c8aa9a717633c0985cb413c61f852d0982d3291a71df105f882d8c2ec609f50efa827343d9a0ac304c485c4c1b121f13050487b8c3dfa44a0a5a9c200413b254531cb09954ca0a66a530b8a82c541b4a55538b5083602caa720c90635828cc13660b8b061882c5416223210b0a9d632413d61f870ba39394adca71ec10f0e5394e18020bf118999d14c8eea09f110cf9158ad4a7749304185294e10021715058a827044e914253af04829f4568d5c53840085c5479f60b14ba29c7c34b4e1545395a3879f416c609332db48c61c1a660cfd190b5414e195a0b6305c587e2c66f60a330699820ac18d60aab23c9c2c0c2cfa1e7d1ced5ae4e2baa0acd0f715ce4e8eea59a2a9c9c2d8c2e960c6b0f7182b343dfa15d4a6c9c26342ca9759390cf85d02ab277b6104c45964e3d4a1714a2c9c20043be20c81054087f8410220c0904ec9824a8327170b0f85828cc3c6608ab0615829ac50356693a3ba9068a8d270aad33b187cf43d3a1e94a549c26cc3f660a330f99820ac18d61eab140d5b24e3cfa45e30f715d24e13660bb30fd98d4a414660d330f99820ac3f161eab18535824e3fa209b30fd9828cc3e66082b063587aac70356713ad898239a8e2775e30af85ec4e19f24962ad89d1dd499056b138519831ac4191731384d982ecc3f660a33069987ccc105609f30f558b962aa270c010fd389f2c13d616e10fb08d5c2922708ad3889dd58c3e59511386758781c3ea94113b10982622fc27096327098358adc2717b122b15384e155a17630b118248c874546138f758c4cce5915a138b0287892d42775a3050c5284e10765de2b909c7da411d279a2b109ce0cc2ec5421385538369c19d617eb04758296c18b63edeb209df6145801441384e196b8af0276ae30bc28c22ad0270ac90fe65204e13d6169b0fcd9804e10e215f0a009c21ccc3c60a330b3e8f0ca9fc71efd35545df8e14b61e5b0675827ac87c57be3960082e9cfb0a0ceb05cd857c42d627adca1f1c5f6c154e5de38b639b1c2dbc76b152fb15378ed62a22aebaf1c2fc46bd617b104c45178e3f6629e90f99833f43d560d02b8f1d69c4a9c609f0b0f1c32b410e60a730519834cc11560a2b190d55b8e110a0ab8b371c27ac3dd63132bd71c261417715ae38b2187e8ad5c70bf10bb18796c2e8e1fa704c488e242e595ce386559778413254ce386569838c2c7154e385f8879c464a2230ebc71c2764bec558e3867985c2c1ad208b8b871c2614beba56dcb071c5874127140e38ef69fd8e12ca1e94afb1c20d4eec56f638afe82d4414b1776385e99a8d2aec717d90b6b59d8e18020aad0f75820ec2ff616c70ef68c6e41a7a16950ff287b742e82))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x179b067585bac14b60c070483826242c9a0d9114a858eee2be2523b192f8256c3bd6160706ca5d6ee17e208eb057587bac19d616eb04f582e6c3c0e0d4705dd8796c140e09f10af89d2ec138a380b0fb7972ec12e2098906ca85934189208d5315dc590c18fa485b0581572ee167e080d265dcf66c7af174bb85f887cb415922338a25dc2ab42ec66a5b05de85ef43f7a087d0489859b416da1de30ff187f7c1b5e1f790eec914ec11d60aeb067585bac17360d1b065d827c49a7609c50bc288ce29a770bf10fac8be74119216d0a29dd10ec3d561f330fd9908ec138a6c3b060082e6c2f360ceb0b75822ec120e1f5905ac8314413421fd10ba0824441aca1f54a91dc27c48eb615f0a11dd50ec13d61f9b361dc27c42be2475b321d550eef296643bbf1e824fa88770bf1068182c0cabb60b9b0bcd87e6c19d616eb04f58296c117609070ba39cf6c115a1f2d0b26826243d9216c90fac5cf6e180209c50fac82d641342174106b287d5417220a2eaaedc32b416c609f10af89156c138a635b04f585fec164e0ca7184785d0c8eb6093f04518203414fe33cf0531879fc175617ab0bff828cc3c661df3062587cac123209950fdf821fc12fe0d7f05bf85dfc3efe08ff067f82bfc2dfe1eff04ff857fc3bfe0bff0b3f87fb41126097ca3adc300416e2325f0ba08296c1aca0821288958d6e17e21e5b055d8c97c3eb22f9d05ac823242ed232dea2adc2fc482b609eb0f2d85d1c115a1f2d0b269198a82b70d9b0afd85fec1802523d0f7e82bf42e822a1705b882034127d6a5bb62d8777c195e1f790eec9096eba965b12be2dc20ac18d6301ab62dc2fc42ec61f793e8d82234191a16af059687764f535485ba7c59c12ae0b70bd306bc92eaac0b75b9b055e8315c176e1e4f0f0f8297c3e7e0bbf0bef9ee6e2c6a5a9aadcdc2f4cf236751b3f4d9746cc737080105a8857f43fa208c13b758328411425deb042c878643be617f30519834cc11560a2b10158340afd371df104188ef042ca20a092e158af0440562408bd4ddc42c2e8d5a9bb22594a6c13d617fb2f3554a6e3f4e531ab14dc3004155a1dfb0ffd8201c19d61deb0bf5823ac198e085b051d85d0413e20ba123b082862c137564b32258b004174e1fa70675827ac3bf616c726c551c6e192a1dfb0bfd833ac13d60ba7298dcb0048615631b852d9552c3cb57d1bb2259886aba3738d90b998836473c1751b84d98fd44ca370a330415880aaf2370a73260d8fb82d23717630f8787e3c3e9e5400b08dc2fc42ec6088d064687e3c117e0abf0eef85cb42c6a7a1b86a385d1c19d609eb04758331cd835621baea590c2c98c609eb360dc5fecfb154c1b95e8880aae837083335b59806c3c2e08370b778247c3e3e1f7704149ecaac0370aad3df587bb413da0d57053b830fc3fee163504149feaaf7d779eb0b1a85bdc2e6e098f054b85a7c3fbe08293795577ae18160a0b0f1987ccc14960ccb04ca889baf3d70aad0bb191bac177a087d052b85edc2cda1de30fef82fdc105272aabb75c20041b0228e90bb051bae18020aad2a7582294194a17170f1b85a7c19ee08292185827ac2ff60be1064a553aee1d608290bab879dc2dee0ce724b58bf02e1d76e6b35959fdaac1d717590f6283362fed70c0105f893cac152e17810f049f1ac19cd476b980d8c61af6d70d510f288d582d6d70bf10bb182234191a0d97055b87e3c173e08bf055f8777c13ee1635067c834b41a8e612b0ba3525ae14b61e5b0675827ac3bf61eeb2f35c5b1cfb156e6b860082fc412820d41065882ac4111217b7053b85cdc2eae1635067c8bd642de17c6b867c8bd6417c208bd28a5857c4c29609eb0ba387e9c52221f2d1aa485a9c2dd60a9b04385feae19f22beb055387a9c19d609eb047585d1ce4c608ad0b2688faa9757080106569fcac186208313c55835443ca25c2b1c34986ac15fa301b06368946415560d810699827cc691161ab84008340c630e0aab06c0834cc3d82338aab55c22ec19760ceb0b758351c2cb617a724895caae19f20be1045e9852c145e17d912b588fac1ac66fcb0661827ac164d78ab8635859ac14660d330f79824cc1456386922ba5fcae13666b1339895bcae19f2762aa795d9cac2dee0cf932b159cae98c66ba32ee55ecae86561f0f3595c263c3cee1635067c82f846331432baa9587ddc2dee163526319ae8c9055552b867c9b8ac3bde16350b679c4ac2fb279d2b895c35ec2ef6612b8675827ac11d6726328a55b8ae836616353b15c2f84fb96662ba30996324efc674533c54827ac13e215f10fc38791c2e8e345eae15c20043be20a2b0f15834cc3e660a730b998282457820d80a415c7ddc17ee1e770b7b858d4bb957fcb8fff85f64105d6fcb85f88796c2e8e08ad0f9685934131223eb05648358c13e20cc30bcd85bac1a4d7dcb8bec82f3abb97544b2b255b72e1002424b06565d72e17e2176304f182934d026172cace5c3004155a1f9b05ed820ec2d8e1ea7250988e3c13e21ded06b1877642d3a0c1905d0836e413d16acb8fff9632c14520b0f04278593c169e1e8f0b3b828f4151e16350b8682f843ef27b4aac65d6d2c405648cb8fff8323c15de179f062f8257c153e08f7051e87de4113e163505f09ed2eba96564aada5c7ffc4056534b0bcf5cd2e4ae60862a9a5c23dc147a68f2a1a5c5f64181d7d4b84129752e144a2c0105d387e9caa970ceb04f5877ecdc15794b85f88796c2e8e526304565c52e2fb216cea8a5c5fecb8c5614b8fc687994115a1e951ea485d1a9c971ecd04e69044aac971635263190c2cc89609eb0bfd9362a9497176306b18258c1a863148a125c3494164a17250f92824043e02698aaa25d262cc8971eeb11f8827ac3cb61fa73ab18a442e0970b63045582aac14660d33063587eac8fb94f8b8455832ac155616ab0519878cc1a660b3304398342c3f561e8b1cb787e8afb170aad24c591d849b170c01055687a542d2a096506b29662eb2c61decb4c5dc62cc315498baa3983002e3174d0b0eec85cbac317) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x43d320c58d4a4dd655697a6319505cbb95469786309fb9c72c20af73f8385bdc186a4296b14bc5f6412ed429785e99e71cc50d5c97860087bac107617fb0b6391a4c2e825417367383062d12f6d6706c05225e3be20a09041a8af02c12f0b6337599fc5ed9263528af8bc20d416a23f5104185dc5e18020aad045283294192a0c9ead8bc5f643bb208cea58bce7847dc23f51375982f3a862f0beb1f4c895a2ba2f1e7104f88da2417717517841a8f66aaa2f0b7905bb5945e8c2e16f6a28bc79f4180a78a0ac8bdc45c2faa79c722b35c45e14de17790b7b5845e3d2a1695270b824843d3a598aa70bc3004c42e08190fd085d028c2f4ce70bea8ecac1156211b0b31828cccfcd621785569505c3d2a1695040c87d94e82f1edd0ef65505e8ec20aacb20bc20042e420ca10eea5605e1a6a08390ef09242ae02f17ab0f19823cc1a167b22bff3c59143cf20d790fcc8ea2416d157e78fea8fb9acfcf0bc304e188e2af7cf0bf104f891dd4c9cd4be78f759cf9e107616c721f358f9e3bd60866a1f3c2864a7a61618aef3c26146e916de786db821dc580175e78600827c4fd8245e785d0827a2f3cf0b152e29897ead3cf1605064c5279e16c61663053192e8c3f064a22bf73ddb9c195a173315388c1a2edcf0cad061985ccc14661f33045582eac3c560a630b318a62c3fda22b0be73c22f411f20962b673c7e842d294ce78bea97a8ae9cf17d52de15539e11f278c8b273c3324131144e7bbb3823ac3dd60beb0675827ac2fd61dfb0f038281c3d8e3db906ca8872aeecf0c010ffe85d04481608d10b8d87c6c19d609eb045d8289c2ff61f5918dc82ff2dacf1fd50b7282c52eacf65670fea98a1acacf1fd51ecd5159e94a21662bcb3c778413dd59678ef88210c180a1e7d04c982e34f80141678400877c416c61f630602894043e0a0a0904d88363410922b8b198487b0414fa0da8b133c77c43ffe45932e539251ca06a080d358a9768c171e099f045b87a5c2c7e093f051f82cfc2fde08290b1a8577ca8a65ea3045587aac14661f330439877cc10161fb33759831843ef279a70557857f416a21fd10f0c85c4444120c58bcd3c7ff43bb25b1304e285f4c58020ba70bd387e9c10ce0ceb0b75827ac3bd617db065d8589c3dd616c730538b3cc1276427905fe94f4c71a15ca78fff831fca94e6c7b0b1f5529ed14e4947281a82f84bb4558a785f08339ad14f50a720539b1ec116d50a7b63d87a5ac14f1f79373e5029ec64e2cf93143940d4101a5da305c78267c127e0a3f059f85fbc105245c70bec85f3ac64f7d27363d8267afa4f6d27363d82e3ada4f562706129949c4cd26926b293c20043be20b3104589b78ad24f7e273093820343bb20aaeb093d8a1cf38e79fabf13d40d4c98e15d906e7896542f9d5627b3e3858943f8a08292ed198a1c17561fab0435828cc1a660b330619820ac1556084b068182c0c16ae1f773013827ac3fee57c72a639d31ac04f0bf10bb18796c2e8e2fc10446832341a5957c785fb9442acf8f7bc7363d85fbaf78f5c7b2fa39b71c196e0a3f04069842c4b2a43d335bd8237adb8f58c7266396b1cdd8e5da322e3c7de484b579c7865682d8c17561fab0519834cc10560c6b055591e4c1a056ec7b14387eac1a660aab058190f4c9e0e16f6ad63d40d4c50e1fab069982aac160643d3059b8577c7f8a175ea663dfc1cea8d74c7bfa887d7aa98f2595057b5931e115e09d712ca82abab18f0db7049f82034c21625950b6f82fdc87a6457aafa3ddd1cfa8e6c7b049f5dd1e17e217630446832342d5e0b2d06a387d1c3f9e0ceb0ef5823ac49157d479740827ac2ff655473aa3d40d4928d55478b0a9b91ce28e2c012c239b1ec2bbd49479ecd98a1ae28f0ba72a89833ac195e171b11778233adc8f564716009544c988d5647b92382c0c2cfa1e7d26f19cd84848e5da2b923df8f43e6e1ef72123da42c2ef25ea337dd904f2988f0aaf3f1e97a8aa88f0c01055687a54f4c61694ac23c2e54e08e17d735c35c11ec08e0af935c35811eff0e4047b02d9e7eaff0f6b87041c82fc42ec61df905fc87ddc3ef23891370556e1ef57a0c00b5c3c2764bb0e5c870b0f85efc12f27d87a2c39761e184a0a250be285f64c2360a2f3e8d5161eb90e0abd042b836dc2c9e0c5f20c39861e10520bf6a0c3c2f4c17ee1ea30ae89816c1b5e7c07358359a1e18021eeb041d85fec143216950f4a87e84872162878b3187e0c18867360ae43c2fc42ec65087044683234d10e611b059682094f53568878b1287f14f5360d2ca843dfc1c3f8a631b17e05fc1edaf60aacaf83c20a43ef209f0a783c777c187e1fdf0657877643ef25d4b34855ac1e155a1763362d877643ef20bbd0bde87ef410fa09130b3682db43bc61fe304f88f4048a756907860082ab42ec61e8304c18360c142616130bd787de4eb76767aab03c2ab42ec642070f418360c142616130bd787de4eb767c7aa103dbfecf80f0aad0bb19b16c3bb21f790bde821f412264ffb047582bac19d616eb06a38346c197674bb04e2934eadff70daf362d53fee155a1763362d82ef42f7a1fbd043e859b416da1de30ff1914eac7f71f0f0fc78253c3e9e098f0f3b8583ca5361f790eec8dcaaf3f70bf1055685d8cd6f61df905fc85fe4123e1f1f0ef787ddc165e1f790eec9442c13d6173b055d93dec13e215f13c7d823ac17d60ceb0bf585f6c3bf61ec7213c877b43e7a7f62bc7dd03ec2fde0c013f1e8340c11fa2f9d2fbd503ee18020b712fbdc5d045d7216cea7bdc2e6c10b60ceb0ef5823ac198e1ffb3ec55adeea6f60abf225d827daa6f70aad22bd82fdc3fee16f736bdd4a6cc13609eb069e87cf47111457b860082ab42ec644bb0f418260c1b060a13061f85ebc3ef275bb3e3d9d9ee13e20b9b06758261cd8f60b3f0efa857d42fca09cd0ba0835949f757c7bac3d971ee167e6c7b840696f0a98f70bf10b2d8241c1312164d062482352b0f70c010bb882dc412e21f6f0ba0835949f7662bb31dd5beee2c86485aa7ddc2fc41736) (ReplayFast.packedGroup 6 0xc9f355799abe2d3e0be12d575eabe72c27156ad57c58d48e356aaf84bc82f4c76564566a957c32b416c6428f3b9785af43d7a09b704ec8780cb6ee08ab0f5582b7c14661f330b1a830cc3f6617df252b831843ef27bf736a75dcbe13b2594f35c793f3ce65d7b2f84158d06414661e511e795ccbe865e532f8f7782f849a9d432fab179f4be95265d2f8400832b410621e5106a8970acdc5e0a3304558340c60360afd04b5831b43e6642530b399b0badc5f08010619821ccd85d562f84008774c41925e090635825ac14661f3304d9859cc10621e5106a89b0be912e0d80a617d514ceeae20c90635825ac14661f3304d9859ccdd65702f8439859cc80260a330f99822ac12d624eaa7e7c31842bd24d4f0fbc90d3c17a663cf10d4858d4c0b64976a9e7c2284edd563cf860082fc416c6176339c991dd4e836175f23099e2a4b4e277e338f1827ac2be209f104c49ef9c64be0c6f0f2385d1c3f4e16b10564859c4a9ce75cb0b9685d042cf21ff90b8985a343e820c532fa787b8c3c8640cf2867878cc19567257051987dcc121632aca867c23cc1a1632aca067ca30414fa5ce2afa7c32b418d6166b0519834cc2d9608ab051582c0c1a060afd063687fb4103a0bb4a1a7c2e54b7ae5b1736a7dbb4ce7254d4f8f7787de4159e17d933159ce4af29f15fd042c5653e1002738f0630859841ac26b8f06c0830cc2c6609330b99828cc3c660d330f998242c11560c0b0f85859ac3c561f790ef882fc4195a0b6323b585be43df209f90afc9e0dc3bb2739323ba969c4efc671e304c4857c413e21faf0b58831c412e21679267182ae4bf460beeb5c7c77c4101240f6b9c7c20043be26d8f0598822c410125f62b6c7c2f4c195a48d72987828cc105644d70fc58212c1a660b330555821ac16060d03057e831b43fda09790b3155a3eb51e48d73a498a91cd21d5a8f9064831ac2cd60a330699824cca61d428f863f82764d81e0c613f079d43c118a430f28479443c62667757322582f842ebd508f86569235ca61e0a330415831aca21e7493348787e2c66f60d33055582c0c734e2cfb063654c3e13660b8b348750c3e62660be13225824dc9a660b36ba87d443c17a61f7938878c4cc551654a6b487c5c54e66e0b14b887d0c5c6265510f989982f84c8964256bf07c32b416c616bd0f5e85b8c136e5b770f0182b7c11561eab2c45828cc3e6617df0619821cc3f666eb2b607c7de49eee4ff7050f9203c172a42573d899a03eca665b12a407c57bca53609eb0fcd857c42d62097905e999f829fef5f772dfb82b7cf6265b133dfbc5f64185d5bf7a07b92bdcb3ee0b952a29857a417a679f739c9957dcc24e5bd73dcb557de3bb25e972deb822baf3ef69632e7b567dee3ee175f3d899c3dae3ef4c63294d827ac3f3609db041d87a9c2be20bd33ec39e9dce7261dd904578b3e48acd4af78462857a499ee69632e7b9c5dc2ebd5cf785ca886a4dda54cf7b9c9886a4fa3670f7227bddd5cf1ef5b1706cc85f64b7ae08ceb87bd816c9e0d50f7bbab9514c71b140f7840091f4c3be15f77adbb825e4f2ed4f7785f8823ac467223f1067582b24eb095b77865682d8c2d7a1ebd04db8780c15561eab1936834cc3e660d610fc587ecc5dce1714bcbbc20043be247d33b3b525de3bb20caeb8bbd318ca53609eb0fcd8276c10761ea73d3b857c2ecef0bd3166d559de3ce20d8505dc519de2f224c76bd3bc3004155a4a130bec8c704b3960963053685b74183216210634531de2c9a160506a4551de2fb221a93e8d82f3af0ef0cad05b187c0c11060a83067182b8c3f6e174f06af87ab411c609d9275b829e4118a083522db85e8c976f0bab0bd587eac14661e330699830cc10e61f2b05d982aacdd662160a2dbc3184d36e439734855a6de8d6e396106b0830cc64da0a33058185cace56e097ca75bd8adc18c21f792ecb9eada8d6f69370f6f5eade72c279370f6f5aade2bfa0c85062c5cade172a4397376958ade3ef24937329b9bcdc186609330519834cc13660b8b0b95822ac14e60c31041882c54be6e0ad504be8780abe6f47330ef85bcde866e0d33058587e2c2e2a0801344b82004178217c1069c5ccde10020c312ccb820c2866f080105d9829cc10621e5106c0995d4912d65378f6f82f84f26f1ea321cb96c4ad26f43973315524de17aa0c35051a820fcad2e1edebf1bdc8dc14f217f704ec820d4f46d56378b8787bbcfb1615eebd1bc77dc2eee0bd32fa8528de2c6a7f06b91bc20043be25c5705ea9935c18c264370598822c410127856b21bc77dc2eee4836bc1bc34bc5a520b51062c520de2fee5036b81bc94ac1959503784ec879dc19ee4e571c6c8e58415ee16350b7b96f5c1aee097932eb56f5e10021df10afe8fb847ea20b510fe885c4416220a093b758321411423faab2ebc36643bb20bd305f897a8c115616ab051982ccc19161e8b328b82ddc130a7cd70562825dcdcfa09eb0f2d85dec61161e25062985814e4461e84be6bc7fe43c4a177b04f59d35edcfa0976aa6bd488c100164d784ec9e35a89af79e706565e35e16ae1df70bfb9755a91af0c330b99828cc3e660b8b0455878acf6616f578b47858d4131d775785b19514c86ae0a3304d9822acdd660b030b399004c3cfa3730a1abc21cc18d66096aeabc5ddc9cae2a4705b19c55c15ee16350b7b961cc94ae20c93f8b5c55e195a4a532e2982c5418620ae511a8826ca9caf0c33049985ccc630e0a33069987ccc11562646a52bd98cc10017257be2d8340aa4af0cc7061d90f9a84af1eef3d59857bab8af1e770bbb820043be268570598822c4f0af09b70fdb9e38ad0af7d970fa285fdc19ee7f972bf382bdaff2f62972fcbdde5cdf2f09eb0f759565aef2f177b0ba38a444d72e1f2cbdcbc5f64962e5b16b5cbc2fc42ec6707310c885b4c7b2543978bec858bafb2f17f73acb5765e18660a3305d58318aeb2f1df732cb5565e9316510ab2cbc33dc13b20bd334cb5665e13825552b4cbd1a5cfdce5e970b7b95a5c15ee0a3524a357a5e186a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd10106d685af43d7a0a3d1a54744067cb20cbf355cbd80342031fff0b5f826fc2d6e30a90f5777806fb0a6d9921099f84b5c031e19355b7380618664336c700ea8045801f601851e9e47b6c0360bf1594820ac14561e2b0519834cc3e6609b3053985ccc72c26eb2d500d9b8c3f4dca01b409827c31403dc0115947c8062fb6083b061d833ac13d61deb05d385d1c134e4a4b0b967700610561e2b051987ccc136617331cb0820c4caea94018f28970abc8030c6136e569006af5e432ee200c7e5c2cae4592fc00c7bbc865db8018bd8919dbb0030c0105f885e4417223d9504c46200616c608852cb387b8ba0032c6f29516400618021e95049085863800317e50fe6600065896202abfffd339c19561e330b2182dacdd3d57ff860082fc411d60a5b22b156ffe11d60a5b06639505c87ce0c3b0ef58216c7dbe6266b6ffd339c2faa3b2b234f822ac195616ab251f92a4c14661e330599835cc105609ab063585dac1a960d2b0f45933fca1fe1fc5367f85fd4c5fe7cff0fbc827dac5ff1fff0fbc857daf9ff7d3f0fbc9b2fad9ff46172c8b533fe184a78ff227f9a2fcd1fd44ff8eec85abaf1ff1fff0eec87abad1ff791f3e9f982fc635150ff8fff82b14f4fe68bf3cbf92dfc2bee0d7704fb8bf043cb660bf04f59d35c15ed4b7f85f887ffc10520dc90be485cfc3d5e0989305f8796c19be082f04f59829af2ff0bf105b185d8cc0fe0c8d0546827dc147e0c050f719104c3cde1771216082b0c100a6de0bd3fc20043be20cad05b19d39c997e1ee30f3e8281419261e93050487e8c119a0dc305ba87d2418da175106c082994dca60954b03fc77c417e20b630fff98afc897e1eaf0b1f9f614db326a3f04b7826142ee209f105cd833ac14b608db06dd95afcfdc21ee330df82d4cdbc2174d06c485e24131209c9062887f42c37f0cad055682b0cca820c79063687ba4a98556bf85b185d8c3ec61f13064985c4c3f46172332a08308ac57f1fff0afb9e47cfa7e6cbf850682bda997f1ec327f15d2fe3cfa5e9eaa5fc30ec3bd6085aa25fde47cfa7e7f3f34855a2fe2fea6286a45fc2e6c19d616bb051c582fe985e54531cb05fcfea53e5034af9fc2fc43cb61e3b055d85dec3f0e17470f139fe3413116b3f841a92a4c9cae38d92e9758cfe3e5a0a4d16a45f4fe2c2a613eae9fc22ac3d560a330f99830cc3f66669ea29fcf3343d55793faa298e364985d693f864d82e6c2be2219f0438584fe3d4609d90af496f7c106a0c7f2fef968fcb87e1f792ea59a03ab47f403f391f5a8fedf764ce6a51fdc0bc16c5723fae1f87de48b8e4e9f3dfb913dab87f0bf1341f827ac3cb617470fd38b0043e5a4e4b2ed15a0fe3dd617fb0b639505ca88e5da2a01fd0e5c8b8e17f6afefddf7cafbe6b87041f5df7ed70e15eeabefdef7c8b0e45c70b7b5ef7e2f8a5476adefc2f542c6a7e5f3cef994ccebbe17df059b820fc3bb25b9b06575d77ef7ee43972bb19177ef1ee4c2ebcefd277ce3be7edf0efb5277efdbe17f6b8efd857c76565edf20efd4cbc2eed7edf8fbc9ce4abdbf4ce70455832ac2d560a330f1982ccc10e61df304058342c16d61e8b2daf9937cf9bf5b1305ab5737ed4261618b66fc20ec2d8e2cf32a0b9a84ac9bf432f2deb96c4c1aee0977373e827ac2ef66fbb05bb826143c4a308b0ffc858143c0a0c533b519ed7e2d1a570aadafc20043be21f7905bc9257c2e621f3105808775cf2be769f04d182f0c5c960a452c715e57e2bfa0b510b828c98292bf55172cb38590ce095615f8b7b87de4da9d7e5f84128289458020ba70fd38219c19d609eb0ef585f6c3dd616c726cf9c17ce8be605f059b9505c87ce605b06575d17eb7721fab2a0b834cc87ce0aab19e082eba90bf43ef0af85c17e155a739f05675817e10021df131cf9064c2e621f3116799505c87ce0a1904eb829a4eb462e610eeb5ce7e59e6541722f758e7e865e5bd736cf9d35c1aed6d9fbec29899a9b3f0cad05b1836f4651208ab2a0b828cc87ce0a190405826bc14d2419f85a89e53afd3f38d9375957a7e3d1a36d0b74fd145ce0954e9fa84f9027aed3f1fa304219927acd3f38d9252b51a7e18661733051987ccc11561e2b381b54a7e104a6412b14fc209458020ba70fd38319c19d609eb0bf59f4cac93f170b063595b8c6981589f841a92edad13f0835272b8e364e0b5509f8f7593f4c9eed409f85f896c7cce3e1f9b11e0827ac9c966b14b38fc57c413e2325f358a56c7e14b6165b06ad833ac2dd617eb05cd877ec133609fb0633857c413e22c012dc39ac52f23f466f04e982094144a2c01041985f4c3fa60ba70bd387e9c18ce0ceb0b75827ac2fd60b9b0bed877ec3bb60d870f7585b1c1ab60835065682d8cfbde1f0304418338c15c61fb70ba78357c3d5a08e30bd187eac10d60d33059982ecc1556084b04ec95c8c976e1edf063085fdc97df541739f7c57c487ce0a1921f7c9e04ebcd7def8400877c4b3de0b31045882024136e78e2a2f7c2ea42f5272f4acf7c32b416c64aef0b5e87af43c9e0a5f050182aac1a661fab04ec96ddc15be1df739319f614fd826f22a577c2764a9de170f067785ddc626615f13ec2825e42d626d5caa77d0cbc18c26d6f25b795ebcaede2e29207785bdc2c6a7d8aa077df614fd8245c70b1a829bc997615deabb7c5a3c15ee7d853f60831bc2cf26266a5b7c3004155a08a5065285a7cb55e2157064f5b5be96a654533ce38e364d2365bd728b79d4d412ee0af7373e835daa2df0c01055683294154a77170516825e414c674e7056196f4a8cdf0c01055685744fc6e7877041a916bca55e17290f948235c2e1e1e4f04ec99ebc18c25faf25a99514c71b25bd70b078776417a64d34a037d0d2cff5f372b3bcb57ebeaf5e168f37ab9816cc7f557afa72b8e582cf5f4c2f04c79aebcad1e6f56b5d7d5aaceb5e2cd12d479d24cd4a648d70b0783144835e60eabad7c5a3cc0b60be131fd516be18020aad045283294146e0cef052f82764bd5d41af847e8cdecd21d5eaf95239395cf55e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x177b0f2385d1c104e1fa71600a93843ff216c5184587d6418a608fd066985cb42d1aece1c87087b8c3cfa76a304817d38619d61deb0663830ede101e4e18b58857c349c30b630f129bac43d320b051aef85cb418fa1f130ba6970b41aeab0e1f07087b8d21c34c1b0b35783863be20cad0f7e8240c115616ab0f55828cc16661f330619821cc1b16174b0bb587a2c3f666eb305a982b14c82e0b9d04028779414120d510eea72d8610020bf10bb1a9184111a0c8d045f82afc2e1208130b5787f3c97ce09eb058d85cec157617470f1385cb4138a0bc51015820ac18560a2b0f159ecbc14661e33069987ccc13660a8b0455835ac3ed60a730b3585ccde8c2cd41573087d0584c20d8104888fd635cc30c01055682d8c3ffa17410fb48d6bc143208d9051f85f6c11fa0bfd06758240c11ba081b0f3e821843dc60d710f6187d343cde880105a9709861752b021060082d8c2c420999228b831f43dc61efd04817d18618a216d10fe882c84162276ead230c20043be20bf17450836bc2f5e08cf42d0ad6844056082b05159ecbc14660d3304d9879cc14e6e3a1058cb2e8413d6161b0f2d85cec104e098905a4828242e221fd10b909dbac3e820cc10fc8aae843ff21e053daf8212357436eb13c3072e8618021eeb0fcd820ec59e62feb2f8378e862c761e3b049d833ac13d61deb05cd835ec170e0d470f758256ce3a6693edad0cb004c53e0ba7067582e6c783615f0c2d0c2fc42c120d890b02b7a845802529f05d385e9c3f4e0ceb0b75827ac173617db04cd87bacd9be5c892f8377a8610020c011015820ac14561e2b0519834cc3e6608ab0b35984242e6609110588836041642f2a1565082c64bdc277dd0f1d7ca8618020d3b059d87cec19d616eb0ef5823ac14b6179b05bd82d1c108e7592d650c300416c60c990f4c82ea418fa17410481823ac3dfa0ceb0f7185f6c2f8e1f132ee97a28610021df105f882d8d0282c5210517878bc97ce9c4104f582c6c3cb61e3b055d821ec2e8e1e270fd3834645802202b0415830ac14561e2b3d97828cc3c660d330f9982a2c1ad61f0b0b3585ccd9a42160906c482824c2120b1106c082c8411421f210b689779c199e1f0544107348617e2176304c497cfcb9a6798d0b9687e4c1a09c5218ef882fc4155a1ffd61a0827ac2c360b1b0f2d82b6c3c76173b055d821ec2ef61f870f2385d1c104e1e270fd382d9dc1829c414810827142fa62c010bb6880ac10560c2b0515878ac14661e33069987ccc15160d6b0f85859ac2e666eb305fea308413120b49050485c443fa20c51046c85da43ede0805440082b131843080105f882d8c2c120d89308482c441b020b21045087c842da208d90bb487dbd100288218f5c9659c5545b0218b0c952fc2be19021840082fc57d82cdc11015820ac14561e2b0519834cc3e660a8b06b5859ac2e6683c10f12826142f0a165904c4828641b1217db061d9842419d61deb0588823ac10b60d812f83857c41642325f196f60f063ff216050b8c82b142c328801148087dbb9b830c0105f885d8d3c82b1c118458789413c616050f8c85c64ae1609893fc68d1bc2c32082d0bed8b65444c1b1c185f885b143f0a17853c0982624bdc2f8812e166fb0617e217636a60998ad2582308b0f12b7d0413c616050669877f4ae1609893fc68b654a3fa15f138e9b40058e021fb5057582a542dd609fb050a64b063be20bf10bb187e142f0a17133c09826243c9a5c2d06c4be2041412637506a8bad03a9830bf1055685d8c3ffa1e6d0bb68578c2fc60bfd0bbe880adbe828341051585e141a66098906c498423c1830aad0bb182ef42f7a087d4e20aad03be830c0105f887d6416b21e2520da8314413421605046485b243fa209f10b96824441736628d1a3788983d68309110fe86ad063be20bf141a087f4418a20d510fac828242f0a3518e1a0c8eac180183418ef8824442e221e99050485b14169241b4e6a0c23ac17d60ceb0bf585f6c3d8ef080f2a0c7ff4115e16df046f8327c112e09df25f3827ac2e0e1fa7160082cd4ef2db1418bf385ebcdff60caef0a0d09e481c5a1419054bf9050283651b04d97f906f2367e9b772098e6b3c835d4b2fcb7b90610020b510afe87f441062171105889dbac11420ca14920828cc151608ab048187e543cfa226f20858332c148a1f3305059bd8b24831df10439877cc1016ae0105047f1063bb217d97620a710698360a72f620c233c147a202b3a8d9fa6c10560c2b0515828cc3c660d3304558302c2fe6166b0ef882d8c3c325b9b7fc083214150a0a090f7185c443cfa1fd105cc8240bff030b515fc0c20043fa23201058894f3b5f030b510afe8d52c3cfa0902dbc0c2d8c2c868480cbc0c2fc41b9217c904c471e0617e21fff05e9828f440561fdd066f820ac18560a2b0b15878ac14661e33069982ccc3e6609b30fb98242c15160bab0605829cc2fe6166b0f0585ccd45021eaf3f4d820bc3c3217d96340827c42be2c1814b40832142e0a302104b7836243ce20989193f995a43cb5c1818400829a411420a1906c085f6c3e8208c1067587f44affe095106c48c0832d033201170e825446041c68185cd8216c19d61deb04758331c18761fff050c9737c14d2096f0b828940461e23040d140c776497ce09eb0f2dbd2042be20b9b042d833ac3bd608eb292b7d2063ffe082f7c40858fdc9030b630b21820350903312b39a57e206db32f0810bed830ec19d61deb04758216c5dbdf081f78082ab361030aad0fff9899cdb329f01066f9505cb7fe0ceb0bedbbc033e030a0d3b3b7bc0684f23e4b0b0c73c062ed21e712e8b922fc13e1d701860087a542d2a1e211b8771c0618020807314d85fac2c420a3b0b0c7ac06865e4e571c6c72c061aa29400c580c9e048bcdf30185f885d8c3ea60ac905e678c06b6720bd3051e93f2306038a0152007f4062e060bbf051ea90033a03b5010f2f828f417a60a0d04bc98a8b6a03a1014280b6404196e0a3d05069e47b0a0316af051e91d14f23dd901865682d8c6852) (ReplayFast.packedGroup 6 0x5bd706078583c3ef22e290bed820ec18760ceb04f5877ac14b60ba70bbd8216c580209f10af89fffc121e09851d9f8c22bfd630c7f4b58820a417c2a3910fbc8303c80de17d90be987f4cd23596b18f3bb2ac42dee77570630825dd472217d90b1287f155b22510ae558c2e54fa5e0c6135c36cac62e1a1ff70673b3cc3c5630c0105f8825041a820cb1055887c2411121767066b829dd3e6217f50bab820a43ef2f6310b7882e6c10b60ceb0ef58331c18761ffb344f82f84a82e08350556a02c42e6e605b0b1ab85042bad80b1bbab87b5de1025bd70aeb67cc62eae08297b18a98c39e6317f50b8685d5c11ce1f77067b879dd46629c310fe28bf0414b61e5b04ad833ac13d61deb0bed87bac2d8e498b2a0bbfe442c31a3318612a04c386631fff04928245c162e0c370b1b8323c15de0d9f0bcf8317c12bee5310414823dbca63b131044f8ee65b86217f5047ba24c43ef2e4013349877653a0189318412ade44fe7db131e09885fd411ee790b4118684c6106a4d0ae098de42d4c618131c518a78c57ba2ce3110d4678c610020cad0514bb7439c63791f0b8698a5bec6317d90f6b6d8c617aa5f96eb18c27acdcf99631aa0bb98c76b222cf2d318f28c4145216e7056b8323c3ceebdd13c8f85c342d1dca31f918a28c6106ac400f918fb0c5386209250b1b823ddb862170d4118c7de417c27be35ba8770c6773262a2ce18e50c557a1ec318400832b42c521e290494834a419aef5d0ca18c2d8cfdcebdd175e89e47dcfa249e71fb982eac2f561fab0435828cc3c660d330599820ac18d6097304798342c3e56168b0af987de51fa21ee30fc1b5f431fa30b630fb1aef45afa345757cc89545bcfa387d10b86878343ebd87d1857b858343dedbbd186568310d79a20c6cf5e8c7de42eadabd1d9e88335c106a751731436cf47bba2791f6ae8af74415ee1e0d0faf9d45c93cdbdd1851a9d9dbbba308010656bb7462c521e290494834a5eba3088f47a8859dbaba30801065682d8cf23e7ee70b868583419ee09770f7b9f8f47ee649e705d585eac3f560a330f19834cc3be6080b0b05820ac18d608b304b9823cc1a161f2b0b458786529a20c530fb19acfd79a20c6d61688830413fa0a851aa58580c75121dd104a882f44183a081d06c08b3c43d621fc0e168c35dd99a2acd105bb6f346195a16ad1dd88962c52f5acd18b21be64399a3098557a8827ac3f4e2c0118456534616c61ee30f8987e0c2bd2d8d120b382ddbb1a31df105f885d8c2e72af511bc5827ac3cb6177b0fd38b0042e260b850f1287fe42c0a0989049c82d244cddaf518f759262cd9bd8f518fbc8e5cbeea30a3562006dd4617c2170d39c965d462bba0a3d0eeebed442e1a0dcefda8ef54417c23133049b87c5c113e1edf056f87bbc3dd6202b04f5820acef2e0a3305ea826cd40a1bd51faa882f542c5e8d50f6a8c2d442bfa453f0481635463d9ea950faa8c3004ef2e509f04f587e6c17b6083b0b6392f9cbe0e15f1050c9737d1601a951f32882764185e202b0415830ac14560a330f19834cc196609b305798302c2fe6ce510567a39439ca39451040063946119e1e190b6b857f4ffcefe40f328c2fc41b324be704f582c6c3cb61e3b055d821ec2e8e1e2706e7bb644ac96cd210b04830bc1002202b0415828ac3c560a33069987ccc196609b3053985ccc13b2c4514a28c28041a02176116087114613b29851056782f3c2daedee0cc28c79e4159e0bcf0b6b9bacc199ef4611907741461b3209796808a6c4340a30c6104ecafe4300a30a3d62007fe476b220976dfc8f2c041061df91dac88373b3f230af90b8f90cbb5f2309377c0073e46141a0936c7c8cc4cc55165034dbc8c2c5c2c6e08ef042f8ee651c02e400c3c8c585c18ae08976dc8c28d548019b918eec85da4bbce08bb065d833ac2dd617db05639505c1431a391b09f9e47b8723dd910af89c74df10256d2eec8c2e6de9c2085af6c8c30a4b02dad9184f59809b9b237d3f3c8f636462dbe16350fef6d6468bde0aaceac8c30c41062171105889edab8b2317d90f1761646106a8990fcc8c2d8c2f8641670f7182214f8a208052394626462bd2869104ec85745b622b60105e9bba443d4609797b4883665a022d690f748c5774117a09796b48bda462f5eb691ba8dbb903ad237fff0fb785da4b0021771313361a46187e15d104ecb6c442c2a741b0b1a9816c17a60c7f58a0b0a442bba09792b039a41b8523668704f58796dee225f0704bc82fc5e122098906c4b524440565606ea48c77c410560a2b0519834cc3d6609b30539828241002610906a887c4411820830f848c25c4167e5ca704069632c10560a2b0b15828cc1a660b330fb98242c1756166b0f05ade03ee230c0105cd8216c19d61deb0475830ec3ff60a1948009f74bb623fd0104ef66c4617e21763608885d7c195e741b3053b3504b19609eb0415828ac2c360b1b0f2d82b6c3c76173b055d821ec2ef61f870f2385d1c3c4e1fa705b3828cc1a66cdc104d9829cd2582308b0f12b7d0413c61605066982624be7e2d9528fe9c74b82230bf1251b822bd868209eb0f2d87d6c2e76177b05038341c3c8e1fa70f3383655e42216c50b02878141312570b678087e343d461ddd24d19368be4230bf1055685d8c3c4a1f850bc29ab8c2e2609893ab1970b454a20b7d0bc8ae00498ee6d996f008335413320bb10f4e877b411864a290ef585c9bb0230c01055682294194a0b9f0b2f85a7cb55e0c9ee808c300417e20aad05b185d8c172ae5416f7082294194a171705cf8597c16be1f2f04e782a543bf60bfb0bfd87fec100e0ceb0b75827ac3bd617eb0f4d8296c11760ba7059d85dec10b60a3b160097c1c2be20a190b0c85da533c21e25058287e142f0a1659357185c4c13127f210ba687c4c18920d750f4c831f561c199e185f882d8c3ff216c50b02878142e32308b04c495c2c18a608c90b4687d6411faece0ef70c300417e20b630bb1b2d84142216110f0885a2414ae0d57068485f9c3bce60a704f585cec1576)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xebc98519834cc3e6609b3053985cccfd3dd3c984f58796c2ef61f870ba3a372307934be704f58796c2ef61f870ba3a37259b930bd34ba8637279a82c390fae4c200416220ac10660984254b9308050562858e51002378adce4e71242bd2d1c9049b8276417a6d0514ba87c727a3920a8ed8e4c257d0b21d1c98b0ab0723239309d941807872613b20a3541807072610020cad0fff87a8c17a60a3d6164828a42c521e290494834a415ce1ee70fab8335c1a1e0b0f044785e3c109e0a4f0b278353c169e92c9041482764146ada48c964c59dcb572097947a870b26195a0b637a6487c0c11060ae30b2b87edc13b20a3579247d327299209d9051abf1232993a8c96c64a1324132ec0c8c264c7ffde1920b976064763263ffe1fef78648207b51931fff065b85adde19395494064820a411ce0b570bbbb032613b2db90c064f3d2415f20a170beb82764146a09794f8073d2613b29748c7a4c2614bda61e250b029c38b2e938749047382d5c2eeedb90c3a4fad2596920d310bb387f5db721eb498bf087d9d0f21cb49d6a4bdd4586920bd70b0f828d5ea924ab93c8f70d277a92cf9104bc9d59b7a931fd505068e09caf5e35a6d6a4c795c10ee0b1f6dc87d5262fea1e0d15bc82fbb2a9309370f8b82bdc2dbe0d370b478327c13be09ef044b87bbc105209d94724886a5fc9209794e1885fd43ef28f9139c97f92617aaaf91063087de4e72609790bfaa70c31c930a25160087e9c13d61eeb04bca70c42fea31333f9f7e9261052170d0b9676926147a16770bfb823dc3bee0b5752007c926d57217a305d587eac54da0a330699835859c01fc49865685eb5c6020adece24e01443e2dec49cba8add435893ec890fef731262c6a9688c624c32b413fa2201048185e742fda0c6cd224c30d56c020af6c224c7ffdd0920bdedc24c30d4f27dd8498bf587b1ca82de849b17fabe25a0920c250fffa5e2360931dd921f374126ff96ef8936cc93dec2be2f1892a0b833ad8e0217db51c47be263ffe15f6d7c4c7ffc2c7e91893fe587ffd0f129789a885827ac3cb697810afb61e263ffe15f727bd827c42be215e978c4833ac2fb61dfb51c487b1c2fd60beb4ec468e26155a54170f4a85a54143209653a0b6762618021fff04068590c7ee649e705d585eac3f560a330f19834cc18d6097304798342c2d16f99104b7835c43ce267dcf8c4c331d75e254176380646264056e1898415828ac2c560a33069982ccc3ee6090b05d5859ac3c16e480c744f5a250512b6898577a5a23ad130b0f414465a2705120bf10f44824243eee08290f5182f4d081215dd0fbc93dec2be2714b6380aebc43d2a0ceb0f328f06b85130bd3650460a2779120c252e436f2273912611b3f8367226144a5c86f644c2ab42ec61fff055e82ef42f7a1fbd043e8244c1a26085706db8593c2c3e0c5f0bdf82db43fc61ebf04ec9861d21120bf6e844c20d5d60190898ae8a0224106a6b87063f60226180215dd356582f4c2c7a082b0b15828cc16661f7904858782c12f2b9090f4a85a541acab509047582bac19d616eb05cd85f6c1a8e0d1b0eed832ec13e215f13a5d85e842d6209c50512934ec1432161904f4832a42e72378b14ce6d426180217410bd0820d413e2605b7e20bdc456281b9098600877ec17f617fb0ffd8201dac120ceb0b75827ac3bd617eb04e28289411d615db042d828ec13e215f1050c931ecc6b60ba10f38827a3ac130bf10efd85fec3ff60ceb04f5877ac148e17473ca58216d94021f2ce504c2fc42ec6bc09044683234156e1f8f05cf9e86d04130b2d0b12834b37813f4090492858dc191e0aef6204b93c411edf409c204828a419ae0b0f0447a13c58813a8f13f836102780120af90feb85c3c19dee0092a2585894c04e09eb0f7585fec2d8e5636f004c5ddc10527f06e004c3004155a8ff10452832943c6e16ef067b820a4cd5d8ff184bcadfc3efe30be105ab6dfc6195a0b6379f88338c2cae1fb7063b85d3c2e3e1ead047196ee5d1e20c6104ec9627be7e30bf10bb1a2bc417f217f9050b85f5c106e1f0f0f0f8242416120c1346f8820a43eed8df184eca97c5cbe208352023831fbcbe30be10fbb697c6f2ce083927bda6bc4104a510b04f582c6c3e361e470ba3926d43c620a914778833ac19361dfb677887e343cca0b2d064a9139d800209d0e778d804c3eed8ef18600823ac198ebaf10ba09505c100e09a10bf5828ec1431baf184758331cfb159af1d57887de43eedaaf1bce98d444a2158af184ecb73c42dce08d7056baf3c43cee0be131fdbf3c6106a605ade78c20a43ceddcf1c678b33c41a620bb77158733c71462e8f0c678ed3c4176e84f0da78f13c41a620b577278c20a4c8967262e278f8ac509e3544b0b129809db1e309eb0f759262bd1e3a3915478c3094a10dc8f1860082fc59ae216410f20858443c2217810f048339c10520be151b882e542c6a1f79041a9816c2fce1dd96db8827142fa62c010bd385bac1976162726e976dc716e21f8d30a58a4445b925416c5b8d899c9026b3718bb185d1c3f4e633f148868dc6152e0c353bab943dc3ef25bd73fff85f9d37220816e6b8c3004155a083555d882294194a0aa50af6825b43eda0cf7041499abc172a7757287b82f84139e17d90fbcb79c4192a1dfb0bfd833ac13d60ba716009de5bbce30bf1267396f5c11560cab0f97828cc3c66160b0685aa1c548e2827104f58796d14e217b104c49fffcc346cf010437629c62be2179b0b7587a1c1a4e0a750f3a821343e8582718fcd820ec13e215f10b5885ec4fffe378b043785da4adba1fe90ffc832a42c71a4718fe98b0043c5a0ba7067585a1c124e1f43063a6a1c6c4ceefb10be98b004145a0ba70bd3833ac2dd60b9b06c38229c13e21ef50bb88328bdf639bb12f8382e6c3f360ceb04f58296c130e0ba70bbd85d1cbe7e6bd3195182c143c499bb18bb89fffc10ddabb1ff5890cbc2c6a0c6156d8879dc2deea391287b9177cb7ae1fc517e0825dc1aeed6310f2d6b6c61052a39104c7943dc8bbe) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e99054c82ea43f21b259860082ab4107617fb0b639845b84b309eb412cc2c6c3cb6173b055daad0338b31fff04f382b5c3e1e1f8f06278253c3e9ed1c90b47be16570b21f790f3b7e1662e1a1e76dc2cfc164144a1fd30be9b47242d1e9619348d7c1663d46bcf121a5a926320b30ceb0ef58331c18761ffb51c47fe663d3a1decdfccc300476fe0bf0cfccc315d2391ef99846288325c5325872c7ccc2004195a0d25059285c943e4a085f048087c048a15fb99860082fc419620ab10f7885d5b5733fa992617961cc4192a140d9ccf63c43f4dd39985f0857db2733cd99422478e661736085b0675877ac11d60cc7061d9505cb9bded998fffb6e4419bdcd9985ea90cbb1b331fff68e48337b6b330cf930d975666195a0b6305ea858d5533286990b5e87af417a6163d2e9f8580b533317df0b1eb422313331ea3524c7c6663be20b6305a8857f4833e080b06058282c14661e330f99826cc11560c7305358332c41921fd1048185c443cfa1f9535c9828230d330c356c147ea662bfa0b512debb8a6518d2ee410f0c826cc3f660a330f9987aad5f01e29984a285d14419227190535879ac3c660b33060587fcc3c32bf80c64cc30c410623bc1058885c442ca23560d24cf986418c2f6197f8c8305c17ae0d0f0477833bc143e0d1f68e487bbc13b25f9705ea858d42bde8e1920ef7fc6610020bd3478c82605a3920a8f05f0859db1e330cad538c87eb5a3921edf738cc2f842feda7198656a8c64175a1f9704db8297da3920adf04ec97e5c17aa163517d485f7c3d563ad16ac868c67323283e97c8ca94655a32089f04ec828d4db95ad19e8e4a55244056082b0519826cc13b208355fc86946610020a8168e487c5bf23308010f40b4724126d991984ecb246417c20cf6e48cc20043be2a119054087f841022b63175d468467efe25f9705ea9b72c865e202b0415828cc1366bf90e70cd30bd1c337b2f10157d866191ed1c90b47a586617c21e76f30cc3004155a9419051482ca43e5216e7046b85c3c191e1e4f0ba7b47242d1e09d90af48b8a4ff5e17db0fed830ec17aa6f57067585bac3bd60a5b059d8216d1a52e4e10f3b6506610020cad67f4826043c5209290447878042e02d1c90547abfa42bba163d4f2082f5413b2167750148283c833e0b510405828cc196609b35f346bfa6e7261676e7f4ef7a507d2f7e98ae88276417a6a7e8cbf4c5775bf221618d3f4e1fa477325df2c3f4f472415be1f17049b87b7c3dde0af77864857742c7acdc97aa882f5412f2d05150a0822bb07d3092568e48327b7bd316156434b67a4124a0d17051b833bc14be0d5f0f97b60442db20c3505e9b60a5f3d3751b3c8da59a3b3d31df105b18574413b20bd34f7487be42bf208ef050f8347c2eee73931015830ac3c660c0b3c1b67ba63be20cad05b1acba42d7a0dbd0fcb826dc135e4a374f2085f7c17aa2fa9045582d45daa20a330b88821cc10166ab705046cba61002f4e905408595cce26202b0aee858f41056564b05198325c196609b3061ab3943e9d308010656bc3a41a4a0b250b9287c94186e1e5f048087c0411ee73930aee9232c186a4e0af874c20054d52b9690fdb82ebc2fee493739c9928dd9b9215dd041fb2e8413d615fd05a88796c3c76173b058ca4da414660cb304d9822ac3fa2d591048182c459ad21f950bb0831cc19422f41113764da63be6080b492087864f29e0c5906c4829a42e0a0a19148085dbb9ad31df105f8824442e220a09492082d241466098904558581488e5b9698400857a4946e9e4105eab79a42c020b0104eb9f37cea360b511015820ac14660cb35f34c5d841061de69fb34832bc1aee73930aee825e548c1f669ba8d9e46cc0b69669bf4d96f5d4cd31df10eee87f744056082b0615828ac14661e330699835ac15e60c0b0bf987865dc82164506a29ff9c1746bf8118788200c12a2099305c68282318d30b630ef982fcc2fe61ff30519878cc1a660b3304558302c14561e6b0481a31245d2dc86986ccb81a419de177739c985775b791e069ffd4828dc136efaa905ab7fea73f520d5f5954833db3f530cad47d4836b565521df6c7d4c20043be2faa90bfbb2ea415021fe10408a1ea613b2eba905ea830d51d120c96f5d4f100502821fd0e5d4c23dc17a609d95354a7904946e0bd50b7b825e5472215dd101592f9c10560c2b0515858ac13d60a330f19834cc16661e5b0bbd826cc12160a8b06b582dcc14e6166b0f059ecbc12eea1a90b8887f443ca2f5c93b75686a610021df105f882824c2120b4906a882c44131276eb0b0287c843c4a0b050fc29b4cc3e91a6a986bc858f5472186a985caa3a23f5530cad39c9b52a42bba09ad2b2582f4c2c7ab4a95ea86caa6195ad4a905d685eb43c9e0a5f05df87a8ce7260bd368e4857742c7a0adf76249592d6953d3c925f3752a6155a17630ae8aa2a43dda09ed0f418360c3cae087705a7ac72351530c010556ba8a416820a29059487ca42dce08d7064787e0418820d6d0476827653452161573149febc5c520bd50b1a9bd5c2fb61fdb061d828ec19d616eb0ef585fac14b61efb059d82bec10b609a70403857c413e216b14694822f4f9ce0d63669482394152a16f5050a734a610eaf200c694c20043be20bf105e9a30a43fba202b0415828ac2c561e2b0519834cc16661f3304d987dcc12160a8b06b5829cc2cd61e0b0b999ecbc181e09797ae4836041b52172152e487f441412091105a49a79c1311e629dd14858f57092098f37abb0a23745308356c149d06b3453e1c90b477a8a618020aad441482494114a0ca5068b828dc111e09d97e14b8724193dfc298b0ab6044186ad8297a1487a8c17a68c2984bcb35c3e85315dd054a8201c2fd60a3b050c85da410de0bd30f3cb4043b053b8491c34820ac1456ebc90f15620a63d4673930aeea80a56f920bd57aa8680a61002098168e482a3cac964be704f58796c2ef61f870ba3a3724101db7c9dde49642c9196089f0af492f9d9b920b9569e46ef277392dbc9ab25857a50791) (ReplayFast.packedGroup 6 0x1fa71600b2de56b3217f6e182c7ffd1a0a0c5705db8787c2d7e1ea30efb9efddeef18d0585e9b07e413b20c0105f887ffd040a0a410bf0828442c221e11054487d9c3dce0b170bcb85e041a12e1050fbc8339bc20b15e90673820a55c0a0a977902830d412f2a1b9670c6b8162ec60b954802827ac15761e470ba387e9c52222c010526acdc43e5a1713041a9816cb85a0cd30fac85f9be40b16310b8d87c6c19d609eb0663acfe5b7f182058fffaa7e5480a16b70f5b8213c183e179f0f51b501412f2e848ea02c7ffc17be0c3575dc6901618020bf16efc834c419620ab1066b858dd800a173775e8bee6417369059042d64016107617fb0b63a8e23800bd0f9061aa1a642eae1ed70fbc82bc5c1f20b9b042d8575c19d61deb3c8d9d46c198e0c3b3f4da99a4a82e80b0edfcd505c155a16fb0bfd8b3cc3d2a1e9d04726cfe6155a083b0bfd85b1ca82e16950f4a8286416ca7416eefce1aa5b3f2be596afcbd7e4104a9e40fafce26643ef21676eafcf17e53c821f79047b697e63dd68ef8e2fce9b64166e7d4b73aca2663b3f317d7058782bbdfd71a9f98400877c43ffe0c81054087f841022176743d482e5b83f30ad9061287b141b8a15e90bec8579caec6080f5b7c63be62ff616c75d5c6dbe63d9e1ed75d7c8779c12f21fff7f5c8307d0891baf9861a87a8c3dae1de7457cabd65d7718af985f885d8c3ffe17f90f0b8307c12120b0905f18304d3671bcf9860082fc43ffe0bd5507c834c419621767066b87f5c2c6e1eb705db831dc2c6a173704eca1a6511f215d705a8bbe65f3d188f98eec87b5d21f2d0f9841485d5b21f31757707cc7de5d171a0f98f51827657ef180f985f5b61259a81bf798fffbede415f21617040f994cc2eeef7798414b95e36ef30c6b0b35828cc1a6608ab0515880ac99cdfb798fff8574566f209570b8f826fd96f317f7041490e5dcaf1b3798400832b43ffea5790f14824a415ce1ee70fab82c3c109e0a4f0b1a87a3de3320a0f0eecbd9642ceee5798fbcb79e34af308010ef8bd6e552f20a810ff0820443f2eeba8d4bcc7ffdb4f20c37057785e7c2c6a0a9f60bc823db42f316c77318705e610521f796f3c828951f31de79f30c8b004174e17a70fd38319c19d616eb04f585fac173617db0eed87bac2d8e0d5b25f7769e63ffec4790f0f85afcf7ee1df7041487de5cc322c01294f82e9c2f4e1fa7063396c5419d616eb04f585facf23e0b9b0bed8776c3dd616c706ad85774e7ddc4798fffbc1e42fae16b72bb182d5c10521f79730ca4f64dbcdf0798fffbfae4183e0bd375dc857dc2bd21f7904bc9ff2c3ffe15f753dca5e043cb6095b04f5877ac2d8e2cf32a0ba06e34f731fff46dca4e649526082f584098e6c3d5debb98fffa1a642bee1f793fe5825e43ffe082f4edca8ee72f021e5b04ad827ac3bd616c74b18676e63ffe8db95840ada443d5d8db98aeeb1e03eb730c0105f887ffc2fc216110f0882a243ece0b170bcb8315dab32163505e982a5d9c320ce7041487de412f2c1b950dce82e546e1c1b98bec8779b0373b59104177fae617e217634f9c82234191a0b13046fb7ce51572fa5906a385d1c19d609eb04758331c2ff6bab9aa0bac9643d2a17c52e4b87d94cec58ab985ea834d42c6a1ddf434c827dc10521f7904bc82f4dd97280b9565cb3863d97317d90fe76b2e741724ce72deb822ac195616af36ff828cc3c661fcf05228582c11e60d0b445cba2e62be20b9b432cb7643117308010b589fffc6f164ce31fe5858e3417315dd7d4cb7b8301730833230989445f491df3985f0827db3e730bf10bb1b08e43bf20bf90bfc8242416120be30609827bd36720bd50bea877bdcbe29688cd9cc57a417a6f2390597877643eeee5f1041487de514720b95689cb54e41a6a9f91254985b3cdcfa09eb058d82aec3c4ef46126e9754e6a21609eb0b0d85cec104eb9390ae8aa96372730aad0ffe9774c2efa0a3b048e822742fd608070f4a744e6155a15dd101592f9c105609eb051982c6c15761e2704d9ba8e5ee225f070af8b1c043d2ad701047582fac19d617eb0bed87b1c2c3242797fcc7a8e61a6a4dd37a309ecbb1473cc490ef77c8e6f236751b72f8a59a43bde16355b44708e617a6a6d905eab67642c6a09795c1c8309410522fc10f2d827ac3dd615e924c585bddecb2ce197d4c835db7073f3d90af4bc0e43ef20be144ccbf1059b21f03985b185bdd9c320c6166c8880ac10560c2b0515858ac14661e33069982ccc12160a8b06b587c2c14e6166b0f05bea64b62e0d7765d49545cb2ce88017ae487b8cedd609c32a6b7cf66104a0a251600a4f66174e17a70fd38219c18ce0ceb0b75827ac3bd617eb05cd85f6c3bb61eeb0b638356ca82e498b5824828642c32b591242f825dbb3b396d95b6c8209410662c0105d387e9c18ce0ceb04f585fac17361eeb06ad82bdde19231330af8827c43bba529f3f9f975044089b6d9857b87de5cdb196d9841482bdbcdb321a944cc69b6775b21fc50414bb96415edbad9e26cab3642ebe0af7322594a6c13d6083b0b63857a462661ea3786487de539b20a25160098f9d2fd19cd9fbf4820d5f881acd9fa6c82f84f73616f6fa6ce5a242dee1f794f2087765f9e20caee26cc57a43d46af59786482bdc3ef215dd1015820ac14561e2b0519834cc3e6609b3053985ccc186a6eb30630a99a44352ce5904576bd66186ab75973ac831859c31b759ef2c97e5d46b25b16f3acc2d8c14f21f792a8bb3644b87e202b0b21820ac14560a33069982eac1ad6166b04319145c5545a359afcb9e46cea368c9953349e3dbbab30c01055687ffc114a0ca50b7782e7c3f3e0c9f05e9833dc10520be10fbcb656477928998ecacc20cc58020ba7067582e6c3bf65f07054a85774f23e080d04cfb23c42ee21e7904376f9663f8aee58ef2ccb00567325d4af72cc3094df2eea58e72ce26649fa64be6fb2cc7f145f821e5b04f587bac2d8e541739f361966531e5416fd2cc2fc42ec6088d0646a0823d4b3162530136a9662d9e))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9324dcb2e65943f1ebc64ccb2f43141802a16506a0858dc176e0c7770e4834ddc28ab884d0b2c7ffd5cca179f0fcf87ffda392fe854ea28337b5ccbba657b32a399612befc64fb32c2ab5f8ca1eed0b8182efc13b2e1c904efbbb158309ba65858b8315c12ae0d5704ecbc995214a0896f932c28d518c9b2658fff85f842ece16e705cb8215d04cb1e577e32c2765e8c9bc6584ec87ffc1b2e0ab70b9f82afde8c98c65cfcca8193e8cb84650bc78367c173e1f3f065fb4725ee4984658400a61941302088f62d266196195aa0650fd68357d60cad1c90f6f6c1962c2ae0650b8685fdbc0cbe7195c42681961002efa505408345da3921f176aa28239bdf4b0cad4bd282eb414be1df768e4b551415bd97a5c3d285855f2320a3d71d261e97774a0a3779526ee97114ad3a548528227d3e72e7d1101582f4c12f2e188e9d2e8e95214a089ef1d2c25e54549a3a58fffb0a95eb4a0d310bb38335c3d6e17b746d2b3697c3920d36c6d2c58552149f5a58fffbe694111e178f04278593d8b4bd1c95aa282a3bf34b0aad0fffafa9419da0aed042b836dc3d7ed1a570e485b7ba34b16156b62a36443fbefea50b8682fdbfd4bf9c576446fa963ffe86a506df82e5c2d6e1f9f76cc858543ffea2a50afb829e41af2f9c57c9261a97554a0cb705cf82afd9c8a16157b926aa97a54a0a3768e4bca97f2322a2f462274a971462e1c94852b0513454b0bd35e5270a9617e216890f73ab913794b1ea35b62b4725114a15e9725285edc2dbef9c505fb87de5ae49e4a58fffa12953f0a0cdec252c7ffd314a1eb70b9fb8293314b0bf1645283225c561c8a5fb92b8293114b1fff0fcf8597d8f8a0c9ec852fe715ef89e0a58fff857a5f38ab8855a92bdf142fea0c1f0afb87de4121ade250b1f7dc96157ea925046f75c963ffe8b257d9282af43e7e9ec50b5f7ec963ffe9325048b830dc11de179f062fbdf13164b1fff065f85efd3d8a09bec992c5d8c3ffeb5257c928244c1a26085706db8587c3d7e08290b86b9b1417a6e8c4da92c5d8c3ffe0a130f2b821dc163ef7c506df7e4963ffea9255c4285c34183ef124d492c265c196e1fef41a27c4963ffeb8850bfa85c34121a0b970b5b8207c2c7e0bd36f12c7ffc105e17d951dc87ffc12f2164370c48d0ac40560bab0bd587ead668acfc51fb9828cc3c660d333053a03e42c160c6b04b9823cc1a16168b04f5be6443cb61f5b056d85dec3c8e1fa704b78de2dc732176904c2a60943fd217db067585aec1b760a3947a482f15e04998258600832a417520d391c2085d03e04b0bf10bb185aec1b760a390bdc82ee4acee17537980afe64131217136c009d9439f8b1fff536287abbef8b87c50b86b1f15fd8ab88506cfbdb138f8b0925576261f163fee09f70fbb833dc11ee0ce70baba4515710a0bd30bfa85835cfa209770becb3715db8a0a794a1882de500026da2f6e2c25e52312abd0e6e2c7f145f82f6590f2d8256c1aeea6c504f5877ac2bbaa178fce2d629dc28aeec540e2b2715138a9d44e4e2c2f8411ed89c5d762a4515fd72834573e882f4c12f2918967986071617c20bf6ff62c2fc42d120ce74f62c5c357109eec585f087fdb5d8b17170f1b82d7dce89f6c5855fa0d136d8b1ea3619875b16172a0c357a2279b171b22ac48d362c2ab42ec61fff496287bb413da0a130b0982d3c12be0dbf0ffbb251459a2d544c962c2ab42ec61fff546282bb42dda0bbd0bde821f412260d13052b85edc2c9e0c5f0f5f82fdc59a208290b6f85c3417a60be17342ab125d18b0b9544c26a317ca8a161576a2bc515218ad0c58647a7163218b0801065687ffdee8a0925059285c941b3e179f047b85c35710a0c6150987dd163ffec7450f1b87e7dce8bdd590b86833db8e8bdd4541a2a3c15c68a0bd359a282e542bd208352f8b92a4cc735b3458fff82f7c186ad384f1a2c2c3417a60979595860d163ffe0ab77bc285cfbba8b0c612f8b675163ffed398f6a2c7ffc1452088f0bc78213d6a8b16776aa2c5c3417c2b884f2a2c20050a8a098178e461517e28ae9450f5182f4c12f2c330f4a2e716459a2c144e4a2c257c59a209def8a2c2fc42d120b17652264517428aa044f0a2c2f842eada1458586b7563828b1fff066f8327c2dbe08df069b8277d4c89ae45852bb29139c8bc645064f85b7c11be168f0f8b827654c8bda454f9c7191613b20a356200a9003748bd1c90f7776917a3920adf146482f4de191ca45860087ffc2c821e410bf087d9c2c2e179704aba7115a39208970b868339b388b08354fcc8225cb14eb884c622fdfc57109f44585f882f4cf38eb845064485edc1a6e17570b86ace13708b17636fc2bc11412260a570b6f82c354f09f045e822b6e14112dd045e02282afc11bea0458586bfae3808bff8556c2b0613ff0b0b0d0f86a9123bf0bef854fc2c237de191ef85edc2b5e14117e0abf7bc2c27dc2e1afeb8ebc2e9e142fea0979314369e175d0ab38505fb820a55b0a8984edc2c2fc42d120a5706ab8339c2e1aad8547826ce175b0ab884e9c2c7ffc2d6e0c4f0fcf82f4d1b3279c70fff857dd9b0aa98556c2c3184985dcd858fff85fd4121a163f3143859141a8a0b632673adde4997e0cab0f71878cc16d674bed4c2fb6642c2afe84c4c2c2ab42ec6c18505de85ef410fab6850b6f70617fd72b88504ef7fa163ffe1ebf06df85cfd1e0a0cded742c7ffc183e091f0f8fb67e36d0b15d1434c830d57509e68585eaa36442c6a0d35434caea1617ee1f79554285f64145daa858517be7a41b5edc850aee92a4c947e0979412c827ad790a7fff05b76f2162ed22680ee42eb215990a1e7905b76b217290a0a2ee642f0d04130a176904f582aec16b19485d5cc836bd48c2c3412549928fd84b1b885855685d8c3ffe8f050b8187a0c1b061e130f2b8355c10ee0a7705a782c7c12be0bbf06dfbbc1410521ff6f782c7fdc3ef2c59142c863c163ffebcf96d8282be42c2e1fd7040faf9643d46653372bc85ddbb60b1fff61828255c18ee171f04dfa97e413d6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x170f0477833bc3fde081f0b0fae9142c2ad5450bbb7eb9706ca17f5686282fc515ca1689058bab91315cb1fff7e7285d9c2c6e1eb705db831dd9b4a170d0bab7f397b9ca08bf5e32773963ffe8ce50fcf8597c16befc64c672c32b416c61fff55b2bc3942e061f03044182a0c3d5a09bf7a3287b64198a0b450fa29c05c10c5f0e58fffa3d942d7e0dbf0bcf87ffc2bd2cf65066f98bfc13b21fff0afba7515f249cf658b0aa36631ecb8e654132b9d9413b21ff77a3279d962e1ad1c9056fb9f4413bebba505e9b39143e8a9188d5b2c7ffc157a0c5f0bdf87afc13b2a3a505fb85c34147a16dec1b2c2ab564cab965057685bb4157a0a570bdb8317c2f7e0bf704eca8e942c7a1f7970e485b7d038a) (ReplayFast.packedGroup 1 0x3ffe91e5051487b9c19ae0d0f04278593c169efc64c8f2c77c43ffeaee50698820243ece08d70b5b836dc10eefc64d772c7ffdf5ca))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103)) (b8 : f 8 = true) (b12 : f 12 = false) (b16 : f 16 = false) (b22 : f 22 = false) (b26 : f 26 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 24, 32, 44, 53, 65, 79, 85, 90, 113, 121, 169, 180, 193, 206] := by
    by_contra hno
    have : (neg 8 ||| pos 12 ||| pos 16 ||| pos 22 ||| neg 26 ||| neg 32 ||| neg 39 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 24 ||| 2 ^ 32 ||| 2 ^ 44 ||| 2 ^ 53 ||| 2 ^ 65 ||| 2 ^ 79 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h24 : (2 ^ 24 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h53 : (2 ^ 53 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h24, h32, h44, h53, h65, h79, h85, h90, h113, h121, h169, h180, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 24/2=12 by decide, show 24%2=0 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 53/2=26 by decide, show 53%2=1 by decide] at ek; simp [b26] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, true, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b22 b26 b32 b39 b42 b45 b56 b60 b84 b90 b96 b103


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
