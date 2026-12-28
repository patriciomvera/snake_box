import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (∀ z ∈ ([(59,false,true),(45,false,false),(41,false,true),(0,true,true),(12,false,true),(22,true,false),(15,true,false),(48,true,true),(3,true,false),(31,false,true),(11,true,true),(31,true,true),(11,false,false),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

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
  (∀ z ∈ ([(59,false,false),(45,false,false),(41,false,true),(0,true,true),(12,false,true),(22,true,false),(15,true,false),(48,true,true),(3,true,false),(31,false,true),(11,true,true),(31,true,true),(11,false,false),(37,false,true),(55,true,true),(37,true,false),(42,false,true),(19,true,true),(42,true,false),(19,false,false),(38,false,true)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 110510650499207)))))) (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 118480929112868742923075716)) (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268))) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552966797)))) (.fork (.fork (leaf 119690002524450360552145028) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 43432789811215))))) (.fork (.fork (.fork (leaf 81605370723245044590043146) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 1187857)))))) (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 97316511015053) (leaf 88520417976457)) (.fork (leaf 97316510998665) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731))) (.fork (leaf 85222285795459) (.fork (leaf 116008879808643) (leaf 1220629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (leaf 83418980840616371454885892)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))))) (.fork (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 118208171532423) (leaf 122712686017380005652349062))) (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26)))) (.fork (.fork (leaf 2080612379) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))) (.fork (leaf 12550643867) (.fork (leaf 12550627475) (leaf 14698111123))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 33537051025421)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 88521357615255) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 1400875)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964941)))) (.fork (.fork (leaf 59927477723173) (leaf 59926403915789)) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125925) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 105015105904783) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783057))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 29140480991253))) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 34638307581975) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282153110))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 35737953443865) (leaf 106115288719541)) (.fork (leaf 136902151184567) (.fork (leaf 136902151184565) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 138001394393243) (leaf 138001528610971)))) (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 8657575999) (.fork (leaf 8657575997) (leaf 8657575993)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 97926681079912863791333380)) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 1630279))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56629748359175) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 127008023109831) (leaf 118211393151111)) (.fork (leaf 127007486173319) (.fork (leaf 1646665) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595147913) (.fork (leaf 128106595131529) (leaf 137826103698209809360273604)))))) (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028197523471))))) (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 131405532717199) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843385361)))) (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 114912858284177))))) (.fork (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 1744981) (leaf 64327403610133))) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 134704470319253)))))) (.fork (.fork (.fork (.fork (leaf 119311307415701) (leaf 134704470204565)) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)))) (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 135804653068499) (.fork (leaf 135804116164759) (leaf 135804653068487))))) (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 1777753) (.fork (leaf 48933972287513) (leaf 66526426767385))) (.fork (leaf 103972048137830297584173128) (.fork (leaf 123709622509781) (leaf 123709622509769))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904298930391) (leaf 136903762043081)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697)))) (.fork (.fork (leaf 136904298930377) (leaf 1794139)) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 122609976598687)))))) (.fork (.fork (.fork (.fork (leaf 140202699514015) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))))) (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 134705544192197)))) (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (leaf 136904835915977)) (.fork (leaf 136904835899593) (.fork (leaf 147497805479605312215908520) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)))) (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 69826572574799) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 140203773452463) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 70926084153425) (leaf 111225898279995991999184944))) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664461493) (.fork (leaf 2023543) (leaf 69826975162423)))))) (.fork (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 2039929) (.fork (leaf 141303956300021) (leaf 136905775554793))))) (.fork (.fork (.fork (leaf 136905775456441) (leaf 136905641238713)) (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 16980599003) (leaf 17114816731)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732019293)))))) (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 139105067245805)) (.fork (leaf 139105067245757) (.fork (leaf 139105067180221) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))) (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))))) (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (leaf 4210995)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4227389) (.fork (leaf 4211007) (leaf 4227393)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4243797) (leaf 4227417))))) (.fork (.fork (.fork (leaf 4325721) (leaf 4211039)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4292973)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4260207)) (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4243829) (leaf 4211063))))) (.fork (.fork (.fork (leaf 4260215) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4596271) (leaf 4473221)))) (.fork (.fork (leaf 4424073) (leaf 4456841)) (.fork (leaf 4473225) (.fork (leaf 4571529) (leaf 4489613))))) (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4473239)))) (.fork (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399)))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4506031) (.fork (leaf 4407731) (leaf 4473267)))))) (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4489661) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4587977))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083))) (.fork (leaf 4555235) (.fork (leaf 4424165) (leaf 4424169)))))) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4456943)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 9663807499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 548875))) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 9664421904) (leaf 14698020880))))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))) (.fork (leaf 1335443) (.fork (leaf 11543928876) (leaf 11677319187)))))) (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 745491)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))) (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))))) (.fork (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 95669054717996) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996)))) (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 100067235512366) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 11677687854)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 109963242962996) (leaf 12080341044)))) (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))))) (.fork (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 109963377180726)))) (.fork (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646))) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))))) (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))))) (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))) (.fork (.fork (leaf 15033983072) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 15033172059)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 97) (.fork (leaf 2348851203) (leaf 2348867587))) (.fork (leaf 9866141827) (.fork (leaf 78582687194285503361908741) (leaf 108312969388163)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 95118293082253)) (.fork (leaf 112711552835717) (.fork (leaf 113810124955783) (leaf 120294539230241169366663302)))) (.fork (.fork (leaf 122108149311589196837830788) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 1946378251) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 51129237069837)) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 103914386186389)))) (.fork (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 88521357615247))) (.fork (leaf 122606352326811) (.fork (leaf 87421577519247) (leaf 105014032031895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125736550106432867944038544) (leaf 54428711542787)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576176900653188) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 95119232770189) (leaf 130303739076749)) (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 64324987297813))))) (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 134702322573461)) (.fork (leaf 134702591025301) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (.fork (leaf 65425170161703) (leaf 65425170161687))) (.fork (leaf 65424633159703) (.fork (leaf 132386453901671256282251414) (leaf 132386453901670706190794902)))))) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524816023605)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 132990990575935767857922200)))) (.fork (.fork (leaf 138001260109979) (leaf 4362575921)) (.fork (leaf 8657575985) (.fork (leaf 125908377215173) (leaf 98531217821735768226848834))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 128107668906121)) (.fork (leaf 99740291233316286277107722) (.fork (leaf 122609439695047) (leaf 101553310987325458780586000)))) (.fork (.fork (leaf 64327135043605) (.fork (leaf 122609976631447) (leaf 135804116066455))) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 119311441764553))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828)) (.fork (leaf 1826911) (.fork (leaf 105785658228184424664186958) (leaf 140202699579551)))) (.fork (.fork (leaf 6778806307) (leaf 6913024035)) (.fork (leaf 7181459491) (.fork (leaf 6644326435) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 64328209031237) (leaf 134705544192165)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (leaf 66528037642313) (.fork (leaf 147498100659037338362216616) (leaf 147498100659037338361987240)))))) (.fork (.fork (.fork (.fork (leaf 147498100659037338227769512) (leaf 140203773452495)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 112434676543674628493180980))))) (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 69827109511271) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 113039213249465437307715638) (leaf 140204310323415))) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 8389615723) (leaf 8523833451)) (.fork (leaf 16980598971) (.fork (leaf 17114816699) (leaf 16846315755))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 114852675792886373586534460)) (.fork (leaf 141304224768245) (.fork (leaf 141304224768237) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975))) (.fork (leaf 141304358985967) (.fork (leaf 141304358985951) (leaf 140204578889919)))))) (.fork (.fork (.fork (.fork (leaf 154751987681179281534091488) (leaf 4399639)) (.fork (leaf 4243717) (.fork (leaf 4260119) (leaf 4342041)))) (.fork (.fork (leaf 4374809) (leaf 4292909)) (.fork (leaf 4276531) (.fork (leaf 4243773) (leaf 4292925))))) (.fork (.fork (.fork (leaf 4260159) (leaf 4260161)) (.fork (leaf 4276549) (.fork (leaf 4211019) (leaf 4342097)))) (.fork (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4391257))) (.fork (leaf 4243805) (.fork (leaf 4211047) (leaf 4227445)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276597) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4505987))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4407687)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4505999) (leaf 4424085))) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 4424097) (.fork (leaf 4489633) (leaf 4473253)))) (.fork (.fork (leaf 4506021) (leaf 4506023)) (.fork (leaf 4440491) (.fork (leaf 4555181) (leaf 4555183))))) (.fork (.fork (.fork (leaf 4440499) (leaf 4555189)) (.fork (leaf 4555191) (.fork (leaf 4424121) (leaf 4473273)))) (.fork (.fork (leaf 4522425) (.fork (leaf 4506061) (leaf 4538829))) (.fork (leaf 4506063) (.fork (leaf 4538831) (leaf 4522453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538837) (leaf 4522455)) (.fork (leaf 4538839) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4473319) (leaf 4456937)) (.fork (leaf 4506093) (.fork (leaf 4424181) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4522493) (.fork (leaf 4522495) (leaf 4424193)))) (.fork (.fork (leaf 4522497) (.fork (leaf 1532043) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 136349106503696) (leaf 1532051)))))) (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 136350985551916)))) (.fork (.fork (leaf 136351119769646) (.fork (leaf 12080144436) (leaf 136351522422836))) (.fork (leaf 136351656640566) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 942147) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 136352864600136) (leaf 16643981403)))) (.fork (.fork (leaf 16644792440) (.fork (leaf 136354475212896) (leaf 16643981419))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.sepC 20 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 63] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.conC 11 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 5 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨extraU1, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [27, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.conC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 5 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 5 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 27 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 41 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 63 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed33Bank.Shared0


namespace Packed33Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0xcb074b41a5a052c092d804b078b41c580c5b828b008b4385a0c2c042d820b000b43f981f9bc0f98379a0bcd01e60ee6c1b980b9a09cc01cdc3d981d9a06cc0acd80b3073341998099be08cc00cd0fa683d301d361b4c0b4d01a60ea6e0d4c054d04a68053079360e4c064d05260126f0e260626811341098009b0fc607c681e306e3705c601c6876303636058c098d00c60f46fc1d180d1a0a8d01460e46c1918091a088c008dc3e181e1a070d0d860586c06183a1a0d0c050de090c010d0f068383018360a0c020d0e060606e040c080d00060ffac1fe80fea1bf40bf5f01fa0efa837d40be813eb00fa0f7a83bd01bd7057a017a873d033d604f408f5007a0fbaf07ba03ba86dd416e806eb0eba06ba815d025d700ba0f3a839d019d60a7402750e3a063afe04740875003a87ed03ed607b41bb505da01dae1db40db502da826d006d61eb40eb5035a055af015a0e5a832d40968116b005a0f9a83cd01cd70d9a059a80cd074d60d340535049a009af878d038d40c6a0a340235870d030d40868106b800d07f541fa80fab0dea05ea80f50775783750175413aa01d41ed583b501b5415a805ab87350335409a811ab006a0faa83d501d57e1b540b5501aa8755035560554095500aa0f2ae0e540655052a8095071560c540455042a002af0fca07ca81e543728172b01ca0eca83650165704ca00ca87a503a5606940a95014a0e4af832501254112a00941f1583c501c543628162b80c5074541a280a2b048a008a878503857818502854042a1c140c1581050205400283fcb83f901f9437c817cb01f20ef2837901797f8279007943dca0ee406e582b900b9439c819cb81390239401ca1f640f6581d906d9416c806cbc3ac81aca056504b200b2c3cc81cca06640a65c04c838ca0c6404658219001943f481f4be07a41ba505d280e9076960da405a504d200d2e1ea40ea5035282a900a961ca40ca502520452f00520f9283c940e48364b05920192874903497029204928049078960e24062505120112fc3848184a042504120012c3f881f8a07c41bc5c1788078a1dc506e202e2c1388038a1ec40ec5e06c40ac5016287310331604c408c500620fa2e0f4407450da205a2c06883a8a0d440545f04a200a2879141c880c8b0522012287110311702220422801107e160f8407850dc205c2f01c20ec2836140b08130b00c20f4283a101a17054201428721032160484088500420f82fe0f0407050d8282c100c161d040d0502820482e01041e05070281810281602041c0506020202f0402000287fe41ff00ff30dfc05fc80fe077e706fc02fc827e007e61ef80ef9037c057cf80be073e419f204f808f9803e07de41ef00ef386de02de406f03af306bc02bc825e005e7879e039e40cf20a780279871e031e408f010f3801e07ee41f700f730ddc05dc80ee076e7e0db805b904dc806e07ae60eb806b9055c015ce1cb80cb9025c822e002e61f380f39039c0d9cf059c019c874e41a700a73049c009c878e038e7031c051c808e070e60c380439041c001cf87f603f640fb21bd80bd980f6077641bb00bb38276007643db01db3036c056c80b60736783360136411b200d81f5983d601d6436b016b380d6075641ab00ab304ac00ac879603967fc0cb014b202590e2c062cc08b010b200581f99c1f300f321b9905cc01ccc3b301b3205980999e01981e99074c81a602a6602981c99064c024ce089800990f8c078cc0e3036320b180319f0e8c068c81464123002330f0c070c818602867010c0e0c8306408301033000c0ff483fa01fa786fa02fa407d21de80de9817a027a403d03dd383ba01ba415d005d30e740674813a023a7e00e81f6907b481da06da60b6803690eb406b4e0568096900b4879a039a606680a6901340e34f06340234821a400d03f5307d403d486ea02ea701d40ed4836a016a609a801a90f540754f81aa02aa405521ca80ca9812a022a401503e5383ca01ca43650165301940e94834a014a7824a004a43c520e280629828a008a438501853810a020a400503f9307e403e486f202f27f01e40ee4837240b90139300e40f6483b201b270564016487324199009930464006487d203d2781d206d24169203481d49835201524129002938792039240c90149301240e24831201127c109000921f8907c403c4c3710171203881d89c1b100b120988018987a203a240d101513c051039120c8902440444c01103e120f080709c3610161203081d0983420142412100213f0f04070481824141004130e04060481020202700040ff883fc40fe037e305f801f8877c037c7817c027c403e21ef00ef181bc02bc405e039e3833c013c411e001e30fb807b881dc06dc7c16e006e21d7106b802b8c12e002e21e700e71c0ce014e202701c71831c011c410e000e3c3f601f6207b10dd805d8c07603b620db005b1c136003621eb00eb181ac02ac405603963fc1960096208b100580f98c1e600e621b300b31c06603a620d3102980498c02603c620e300631e0a3002310e18830c010c6083000310fe807e8e07d01bd105e801e8c3ba01ba205d009d1f00e80f6883b440da015a301680e688334013470468006887d441ea00ea30da805a880d40754783540154412a201501e5183940194414a004a387140314408a010a300280fc883e401e47e1b900b9101c88764036460590099100c80f48e0e900691054880a4072460c90049104480048f0f88078881c443620162301880e888344014470488008887840384606100a1101080e08f830401044102200101fe183f801f8437c017c380f8077841bc00bc304f000f087b803b8781b802b8405c21ce00ce181380238401c03ec383d801d8436c016c301b00eb0835801587f04b000b0879841cc00cc30530013087180318702300430801843f401f4303d00dd082e800e878768036840b4209a001a187a803a840d40154380a807284194009430450005087c803c87c0e4036420b2101900e90c1a400a4209200121c3c401c4206200a2180880708418400843c104000421fc107e003e0c3780178203c01dc1c1b800b8209c001c187b003b040d801583f01600e60833040980118300600fa083d001d070da005a080d043a801a8302a004a0805007907839001904148202401c418310011041080008387e003e040f00370305c001c0876003607c0b00130201810f400740c0d00150202801c81c190009020880008187c003c040e003603c160006021d0106800280c120002021e000e01c0c00140202001c0183000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fdd05de8217262930d89137082cc41aa208a905c087f04178217b515f08222278930efd067e8217268930d5106644912613e61ff30fd982dcc16360a1b19784be261b4617d29bc4c3a34411127898fd983c2a77130f5106984ae261ea60ced050e48e26129622e105984b6261c960c7305654962612b21f931a088292a631309f3059848626163a0e130bb18238c4d130f5304ee83c9c6513179b046348a261d360cfb18444b226138209f1042882ca2711308ed05164a2261df63089867185e12411337b1040082c744de217950fca821541cba175d16844f426596226c09684cb8244d820d1d0bcd8291c1c4e0d9b11f88aac25c1326091df88389a4c130e1310f883a6c1a4e23f107a985d8c10262ff1053a8381c2f360e470676824725fe30ac304018371c77e3086f0bcd831e4534123f185618368c182626c10bcd8381c1b8e0a750401487c61bf60e95063c821ba6de309fd042e49bc656e2176311784abc61cfa1f849978cb6c4104522f1858e89b041a3a179b06238231c1c4e0e9b0ff18204c1b4e17a304ee833b441c12b71870989b041a3a3a710bcd8311c148e17a3071383a6c1b363581069383a9c46a126718bcd83c9a74e30e131360834742f360c47196083a6c1b460d2707a94a1c62ec60f529838c2004163a08e9077487fe26f630801058e833a41dd20ce30bc28b0841df52db1850983ccc750125b1874d8321c141929b1926883d4a636308ed0606486c612e60b0a9f58c332c18712eb18fea82e026d6317c906e8836c275633bd1076d4aac615860f070be38a2c27963179105ba4b2c62f360e069a58c5e44176124b1849983d4a71630e2906644a2c610860d749858c316c158d20b19b18827027e630801054d8376c4e6309c104c885f225663080104cd87dec138208a1079087fe24a630c631c98c2e0c2fa5293194b085f2262630e13059483874134a25a09b18c2a6c17360e9b0bcd8236c4c01223185098280c1c060dc29a18c30641ab1243187398252a70630e3504ee4a0c61c1609889818c200416423fd184e082a6c1d36095b06f04ef463f36094695e8c82441d1133d187158279247a30801069383c9c1d36179b046d82e6c176221d185c8827027da30d1d19c083d4a6da3091d057685f2275a30e130732825942f920f53041d8d34618b60ca69268c3a6c1a4d38d184c187e4a51a30ba105c04c346552209889068c5dec3ef60e9b06cd8376c1a4e0bfb1c408c44246a317d307a94f5461c320d5896a8c362410360a1b073982dcc1a161ff304c4820a41661365187398994612960d589d28c31cc1a352a518be689244130e39011c404b14616e60a1a9a28c7ffc18fe0d8d075f4a1463ffe0e1705268325a7f2317b517c8cd584104537918fd988e424f230c210fe08262475c20b3091c8c292c12b13d91840089b042f360b9b04e082e44176208db076d83a6c3f360d2704a38ab0255230b0b04b98352c1ab13c9186d882ec417a224109248c9b042f9a179b05c34c246173609c09048c2c2c12e60d4b04ac4dc463f660a4a9388c7ecc1c153b1184768387256230a1305c583c6c3f2609250512838624a230c2906644e44618120cc89488c5e6c17353111960083a5242230dab05b982d2c1ab1361186ed838ec2f9209ed05e887ea244231fb30bd94f0461702080906644d0463f660b1a9208c5e442f913811870583a2250230e7305b54c0461a160e7307154ff86163a0cbd11f04df86191a0e890bda8af861616097304d548f86157a17d29ef0c2c741e860d0d0fbe836e273c308b507164a786191a26e1197085ed27dc317990fc24bb8610ba36e18fd9825aa4dc30c8d06984eb8645c20d0a9570c25cc1a9532e1875588b861ce60bf29e70c384c15863d809a70c7e0c2fa524e184a58256271c30edb0fcd8251c1a3920e1858e831f410fa0d329bb0c376c4ec30e9b1db0c311c1a392b618bd483a5446c30807068e8316c1a8d3561840d839cc1d55396186b08a58613da1fa898b0c356410463e6184a5839cc103536619f908c98415922d211e104c9861c2626211c3083714178a1f9f1f104e1866842179b07138cb043fc60d2f109083a94634228a104d88247417a22da186238e4042f9125a1877683d4a7343179b14d0c5fec1d2931a187098236c1db60e9b0fcd8376c1a4e09470be483d4c1bda091c9650c2ed46943095906d582dcc169528a18709824cc73820f529f90c2004118209110fb3839e4176609b1196085e6c15b52d21840082c742f2a0855068e8fe0416e921219fe0834727c430e95196085e6c2ff52621873c832541c5e0d2f04578f08665822c218bcd89b0268430adb0bed8391c136217c905d4824727f830c4704a38351c1d361f9b062d8376c1db608070be4826c41b520e949ce0c349c194e0e9b062d8236c107620c104d849b061c8e0f271560cb0041a3932c1858e8231c1c4e09dd1a60c7f8c18fa0c129c60c32e4177630c1874d821ea41830ba90be44fd0617660801058e83474188e0a47072383a6c1b36179b05a38361c1c4e0c130ff1831f413ba1795062a83b324c830d8904f2832a41e113241851688906188e0e9b0bc34b1061d360e3b0fd44910611da27809c20c362410220c1107184810617aa09b49fc0cda041e0d2f8185b5839cc11352781854a8b004183a3381869388e061d360c469ec0c274c10852d81846983d4a6b030b1d049e822f418252981842e830d46a020d6a9f40cd0041b112e81861a826d26d030d9b052349a06153609c09d40c22cc3f252a8186c487ffc12be0c7f06644b206166217c106ac4920611da091c9c40c31a41cd217c89840c36246e020a129f80c224416612f0185d1827726e03099306c98332276030d8905098352416921f929e80c22cc150608229a80c31cc1155250187468347272030e9b06ed4a40610ba0b810fb582dcc1ae52e018723834726c030e9b054d498062fb60db11500c2f442f9132018be482b4413813c018bdc82f625803300107094d00617020cc90539839cc191530018759836cc1ea5) (ReplayFast.packedGroup 6 0xc8b0fd9839cc14960b6b13148356272ab09830bec4a55617023e811c5485eca7cab3665170a820041b122515188a83234111a2fa51b028ce9413820dc1048c8e254592a0a09194a87ecc1e16096b0664898a43f9209590be48352c1bb617db04b983a6c2f360b0b0bbd835ec1e12177906b887fe2652b0a4b1432827f412b12c9585c08f014492b37910bd94e2561b120b05054c82e047d0217b3043987ecc18e609f3070582bcc1e122d158668820a414612515990a82c147089291585e083c22622b2de5054c83a644c292e1584008c6941639261584008c014564a0a6e990ac20041b2a084f0fd7824bc44f20c7905fe83a546fc20dfb05fd83cb41d360d9b1bb082a6c14762c890be44b79664ca1fb30bd983c2c12d638450400836244c52095904a58352c1ce6097305f98206c16160b31041183c441906296506648353c14de0f2f063c83a541bf60bfb074d8366c153617bb04e0824641671296586c48fc0410520b81050483c226ccb08010767835bc664a0aae9932c27cc14960b31062c825642f820bdd1432c362c14960e19062c4fe961d9e27a497d2c323463b20ebe93d2cc764177d3ba5844d8b6c2574b0c8d185c4ce9663b20b2e91d2c27cc2fe61fb304b982c6c12562db104f24c69611d20ee9078788d141a1d36a59a52836224d4b0d890fb9827cc14560a3104f2828a41d2134a58514820a413ca301107844c2961002302506a785f7c1cfe0a6f13128ac961e5e3325863c88c961d2a20d106fd83a6c15360ddb04bd827042f921779048c827c43ff1262584008cd141b8209c1054d83a6c188e2729075f82ff4191a36389812c2004163a3545047483ba4109e0ecf078788d141a1e334505f483244458a262904b582dac3f660e7304f98332c11960b310bac83b0c3fb122c586ac8292c1c961fb3063983d2c12d60acb0bac87f6478020e830712821741d323ad899a2cf06447d12345863c883445a8b1fa304024d51610022ab910228ed64708a2a4504e08370447d20d6f063c82aba548b0b9b1b0285e6c17fa17db1d6c891163f9217c89c22c3654172a2f59113c4811615320e99133c8d6141b2a0b95048082a7461720bfd0646881e26b0b080106c48284c600a0c8d04468f0146c0a09c106e082e042f6608730539835cc3f660c73073982dcc13e60a4b0415828ac2fd60af306f58226c3ed60d5916d88217413ca083d06e18350c12260b2505c4828a419a20a309b02c2a6c1d360dfb062383a544e522f789e02c20044c521f6b05b9835cc51720b809802c36247df2262904b582dac3ed61fb3073982dcc13e60e0b0645835cc16620b8105e08224472220f089f7cc200456f20b8106e08270415360b9b074d85e6c1bf60c470bed83a544e5217c90fe489de45ef30c6f063c82cba4ef337c9079689b0256f317b30539835cc3f660e7305b98292c2fd6089b0fb5835645b622e79842e820f41045267998ec82efc17fa0c8d19dc489e63f5e092f06ef831e41d2a387984038316c1a8e2728903cc26d415560dab063982dcc17160b4b1ea84cee614260b9d05018380c178617eb040d8286c3f660e7305b985ecc12961ff31d5ccb20417012ab99dec82a64797122b9870182f0a79730801151c882e461723c19145cc3704653130b998ec8377a41730bfd06468d8e478320d9505ca826d419560eab0fd9839cc16360bf307158206c5b620b3104118376413c9363985f48324447120d58951cc284c173a0a0307018c764177e0bfd064682f0c2fd6081b0fd9839cc2f66094b1d144ef66142636d905018380c63b20bbf05fe8323412b23e6105e14c76610020c6d1f6cc9264735209c09b6cc200469b232989d6cc362412b23ce90525830243f6634989a6cc370447d20d9505ca8bd641bbe0c6d1cd44bd6617fa0c8d1a50826d276b3080106c483a5441a20dfb074d82a6c1bb6097b04e085f242ef209f10fe487fe413d20c59052587ecc1e1639111a744b16610022e99074a883441bf60bfb0ffd83a6c1b361f9b054d8376c12f60a3b076d85f24633209c10bbc827c456620b2898ccc355c60e2092905d84ba6671322a9906ab8ea6614f20f0e954cc2004653309c105cd85e6c1b5a26c09a4cc3c2c19912499961082e6a713308010620882626133371904ac482661b5a39a89f8cc256415fa3f689b8cc362414260a4b07258352c3f660c7304b985ecc1e160f4b058d82b2c16160b81066485d643f260a0904c183c24105208389e0cc2a641d320b810bd9835cc3f660b73052587dac4c523fa89bf4cafa416ae0c7907ab4afa614f20e79041748fa64cd2262917d44b7a62f961fcb0fd9831cc14960d6b1314825627dd30a09060482e047d0234a90bd94aba616160e889974c5ecc3f6638109e74c25646e2234e9876585f2c12f20f049474c2c24190930e9871b829e42edd3f699314835ac2ed61f6b1334831cc12e60b730fd287f2c1a3609cb06b98258c12f20b81050482a125cd30c37053c835ba4cd30d6b0bb587dac18e6097305b987f2c13960d7311d44e1a612ae0a7905874c1a63f4e2069853c8239a7f532e2906ac4bea612b20a4b0fd985ecc1d9617cb11d4c2e0412f20a0907824d6a617020a9904ac4e6a64d820d1d0bcd8311c148e0d7b074d8366c2ef20ddb051d8acc42f9209f105944d2a63f661f7114184e2a63f660a9118c44c2a614c20b809054c26247e5321b106a54bca611c63ee09b94c338c3fc52729863683472765317fd0ffe82772665317a304ee48ca610020b1d0709823a419d20ee9040285e141b4628709f14c36b46f112e298bf4821726c530e83042e498a615fa36f09d14c356454530be905c04c8a614260a03070185f0a58530e9506fd87fec1d361f9b1f9883b6c17613fc987058db84789137c986c48d3243f6609f304058382c195617eb137082cc42f6a0bb50fd087f047d0208a907a8822241d120ef10772839543f860bbd14c04d3261b1217b30785825ac16360cc916d88c52417e61ff31224839cc16e6234987558286c5a9317b505da87f0c7293)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa731f3e839cc1286377c9c81c3a8c3ffa0c129881c29f414592103879c823627c072d4904114b80e14a20b289b01c28d41ce9260387928201274070959072282cc41cb20d310be0894b415220e189c01c5ed414420d589801c2c741536085b074d8316c184e0ac71d948204a67fb0e27177e85ff410252dfd842e8258c74a20d6a9cfec2d441a8529fd8fe0828841b06082505ec4bbf6163a08c707138277410260d3d0ff148bf61d360b469e7ec24d413812cfd857a830d269fb0f4505db83a6412b23f290544483f6130a08e505424bdf611da317c9bbec226c3f25277d976e8347276fb0a13066982b4c1e99237d8bd9829cc3f660e730bf58ee941045297d976e8ec4262fb178d176e824727cfb17b3053987ecc1ce617eb044d8e1f264fb0cab075587ecc1ce60b1b040d8e1f65b621fc2943ec5e345dba32dc903eceac41b613fbd8bda8e524176937bd8ff98b1443f853bbd85f98fc02577b1fb30739825ac1636081b1cde87f0a4b7b0831045c4e6f614260943072187e4c7a02085c975ec3a6410b936bd92d88311a4d7b0b1d07098348c16461fe2915ec384c1ac60e33042c826e2497b1fe30bcd8389a517b080104e885f4444da09c0979ec5e0c13b9373d854d8376c64013b3d86c4830e42fb208110bac4f4f6723a0e95161487fec1da21f9b156e4c4f611860eb8909ec2c741cfa0858971ec311c6c02283c931ec9d841a4d3a3d869383c9c194e0e9b0bcd8316c11b60b9b041d8afb2507b0c4704a383a6c3f360ddb076d8afb24fbb0f5506ba4ef761b121f650fd28219463b93ddd84d285f4a5bbb0c830be94d77615b634b1150e4e77610320d5894eec7fa4170131dd86bc833242ee20df8976ec251c79ba1f9b04e88ab761db60db0996ec23b41d5a091c9e6ec311c128e0e9b0fcd83b6c1b620bb105e88fcc27ebb38e105d84bd76168e0e9b04e349d7610020b910bc8882c266bb0d2707938329c1d36179b062d8236c1736083b06d88d7b454012e5d86c48284c138a0d789d2ece38459392a5d86c487ec410e20c889e2ec28d414e92c5d84fa8350a68bb2f9d05c0491763f720a589c2ec384c1a4e0da71f0e481765c0229111e8e4be7616e209889bcec7ecc18e62d9d05e5830942ee20ef89ecec5e6c5d392d9d86c483c2c2f96257506644a6761c2617fb07938fa765c3a0e94974ec35ec1df60b790bc24ea766ec217c906b28ad845cd93c9d933682472593b309d04004d27615520a3317764e27610661fc2944ec2c6c3f25309d86d882ec41da221d0978ec319413c9371d8fd9827cc1a613b1d86d882ec4100209d110e84f47610020db1163683b441381391d86b2837441d2a2a6d06d84f8761a660f52970ec3a941ea5361d87098269457113a1d8bcd85f6a543b0adb0bed8dac2443b0ca507a94f076163a0e13075c82ae41bca0b650fcc83d4c4a6209dc97f6c31cc179537ed8400823843ec209b895f6c20041b620bb10768837444e6135ed840085e341b620bb104e88264413813eed8528834e25ddb0d8905098260c3f260b1b064d87ecc16e60ccb05458332415220e2505ec4c3b61d5617b49076c5fac10360a1b0fd9839cc16e617b3075587fcc4ad93d6d8fc98be0410b9356d8bd0834c24adb0b811cb6c2ed43f420d3098b6c36c41d7230c1046d4b9b6123a0e951336c351c18b608069536c7fec3f360eda9136c236468da08009636c36441761346d879082a841c71386d8fd3839e42ecd306d96f483c1240db0ae31f148b16410f20a13151685e743f3a0e2304918264c1b261797040785f3c1d3e0a4513568323463b21fbe9356c8ab4135e354d063c85dba455b31d90fdf8b2b617fa3639109682cc41a620a91129687ecc14960959054c82e0452aa0873060485e9418e61fcb0642494b61b1217b307858c4b668920b809096c27cc17e61fb3073985ecc129635a89516c8b34176e0c9f054782c7c1dce0a1f048f83a3c559a0d451b668c7641a3e0bfd1f668df245aa20a910598827cc17e61fb30739825ac1636094b15464fb3610020f2d1f6c4db36185e354d063c836ba559b0c8d18ec8347a459b0d89050982914409a0ec504e28379c3f6e098f05c78367c16be334d06468c76410bd334d92a6828bc6a9a0c7905d74d536464a080092a6cc93416620c911e0c8b7a41e0a31d905048217c17020bfd124a4c93613e60bf30fd9839cc12d6094b13148d8e4783209589026c3624411a31f5064082a0410220c1104648259c1d2e328d04988963613e60bf30ff987ecc1ce60b7304b582c6c12960a1b1546cb6c47919328d86468c7641c2d3c8d93148356448921fc31c46c2564107a308d8bde82172411b0d890740826043f62087105a482cdc1bee0e0107848382c12160d0b058587ecc18e60e7304b9825ac16360b8b05f9838ac10360d4b16d8880345fea262906ac8208c107a0e189006c323463b20b7697fac284c166231d905bb8f12410460dd904c1827946beb1fa50fc9497d61c0e179b072389ca263eb297506b482da42ed21f6907278b5d41b120c5905258252c1a961fb30739825cc1e1617cb05f982c2c4aea0b31066487f24105217c904c483cb46ec12d7586468c764189d2575860485e941e092975985287d9419ca1fa50bd28f954556a0d9505ca8213c2fbe093f103a87ecc19562ba5185c8c1d617fa09b4903ac362414260f0b07a582c6c199217590fc987f24152209830be4820e41bb60acb074d831cc188e0df3139482cc4756b0c8d06ef4aad65c6a0d4f073f8be9463b20ebf05fe8d8e478322de904ac8292c12961fb3073985ecc1d9609eb05f98206c17020979069887f0c14120a8505a8836f41a852e3594ea8a8d46e323c191f8c4a8d61b120a1305018240c6baa1fb30785833243f920a910be4820e41bb60acb074d831cc188e0df3139482cc4191a0bbe9aeac5fac64520c8d1fd24a7561b120a1306e08324417d22cd50fe4833241e162b550fd98280c7d612cd5840082c742f920ddb0bed83a6c2f36177b05cd8270411d20ee916a24ad561e16) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81f15b5825641ab20be904628b3ac45d708230641899aa59d717eb0ff58206c3f660c73073985ecc16560eab05c08298476d739cb05da4adae12960e73040d8208c190608c51335495ae7e820ed515284a5ae176a17b504c483a2418420c6105c0499ae1c261fa311d583a7c19c61fe306138289c1c4e0e9b06cd85e6c1bb60d2707538391c143a0aed06768fe0c2f9123ab858e8384c140a2cad071b831344d823f41068e85e6c18ba0c4706bd823ec5ba62efd074d85de41e7a0b63069388874100928ab86f4820941ab2324304fc4bcae12b20d59054c8a8a27657392b041187f0c62563cb3042e8fef42f7a34a09c95c5fac74e62ee09895c362414261fc31815826f4489617bd06de83b14138a2de9044283a34143e0f451415cb0847645302b842e825ac3ed62fcb8fd982dcc14960d2b0655835cc12b20d5905f482e0414c239cb9339826d253970f450462823ba43970d890509821c418e20d49040782c046a96096b06b582dac3f660c7307398292c2fd6084b0fe58226c12b208230fe18912c13060d991d80820cc63c5354b842e826f4489617eb040d87ecc1ce617cb04a5825641ab20e9906f482edc136e0b4507468f28a48970a13041187f0c130617bd0521896225f17388106ed83a6c188e368a95c5c2c7476462dd306718b62e76060e7d12c5c7e8c5d39398b842e8e9cc10461fc304c18ea2a5d170a3304f24da2e1d1a268b84768207275170d89050982174148617bd04ac8292c12961fb3073982c6c1c561f93056283b1413c9270b86c48284c3ffe0a6d04b685e4c1a2e0f170fbb833dc1a9e0e5f041f831fc12fe177f0fbf8392416260c9314398217414de3a73041187f0c188617bd072182ef412b20e8d05258392c12960b4b0fd9831cc1ce60b73067983d2c15960b2b057582fcc1b5617591fde826d469e609690beb822b449a60b549a79c948c49020c47052383a6c1b360a9b075d821ec1a4e0ea70fac899cc10020c0106e08a7f43f820cd104e0827bc1c621fd10beb829e478392673845682d5274e717eb040d87ecc1ce617b304a5825641ab2099915144a1ce12d60d6b0fb587ecc18e60b730525833ac2fd617ab06f5835cc12b20d59041187f0c2f7a2eb305c082fa41b052eb38bd08298458b926b387468948c62652ab3853c829ba65670e830bf48c5827967096b0fb587ecc16e60a4b0655835cc12b23f3385da8e00c6151373392918ecca4e67178d13604ecce11da091d06238391c1d36179b06938389c726708131499cf0cc18253133928089b04188e179b074d8389c1a4e08131c198304a4467179b17004f0ce163a0e1305b187d8c7e853833858e8384c174609a31fe9c27741ac60f529be9c287415da0ced0be483d4c6c3a3dd384d18d3825ba70b1d04638389c10260c130fb18bc0243a70e1313608cb742f360c47071383a6c10260c1306938b34e16c634d384d183d4a49a70c9105984e34e2fd6081b0fd9839cc7ea7096b04a58be0a6ea70dd7052682f7a76a7281113144ad4e46c20e950709826947da12d539ca982a3c14ca0b0e9ca9c2da42ed21f690fdc8984a7ca71fb90fe18f9f474a52653847882e0274a7081b1f898804a64a70e13068e8311c148e0e9b06cd8349c1d4e0f5304d28268c7e0632c09bc9c25ac3ed61fb305b9827cc14960d7316a14b64e756a09d69ac9c7ffc18120e8907848824c60da0a9911a182ab26d270a4b04a58352c3f660e7304b983b2c2f960e2b05858c78c13ca0f091049c23e412f13f1392188b84a5e270f0b064589c4e3f660e730525829cc46270b6b18894f44e10b630b104ee4d44e1af608fb0bbc8201252270d650be44c44e12b22e13175e4f84e3ec609dc9709c2564686231229309c311448ba0a1305258252c3f660e730be58206c713a08849409c362411520d309009c5fac10361fb30739825ac1296085d074c8256247c7178d19ae4f78e12b2356d06cc4d78e16d21769052c4e78e2f1a277c94f1c3a346ec131e38fd28321243c70e47050e4fb8e18262ee3874d8309a6dc70ef9061e837e275c70a79055b4ab8e11123f631171c382c1a160b0b0fd9839cc12e6096b040d826ac7c053f6387728ac8a5ec723a3163189b042f363e6312b18217412d61fb3070582a224ac708c504db8206455220a8890b1c3cd413813e6385448382c16161fb304b9825ac1a96085d13d18356258c70b151c408a9742fb60e0b0bcd87ecc61a2096b042e89e8e1bba081904db8ce8e3f4632c091d1c26f46d460b151c408a9742fb60e0b0bcd87ecc5dfa17cb1a514da8e69fa0a89070587ecc454532a392618304a454717cb1e51cd28c58422efc9a51c298c19c6224305db4a28e12ea0e75069a82cd413ba0ad504e049c8e4e220b1a9d91c338c5df92b2396d882c6c4e222a5c9e91c5e6c5a4708c7071389b0a4a472c2104634e48e2fd20e83071e4c48e15320b809091c200449322e2385708cf0a6c4717b30fc582c6c17022db106788262461a2090b068582c2c18e60e7304b9821ac15d6081b06a58256419e223c299e1c3b84138123c386008d0c414420be906cc85ef41b863b7d06c14870e3fd208191761c2e046d870999042e49b0e163a24c319fe8304c1cea097505be82af413b924c39d9482c7271870b1d07098238c2ec63f4384ee83a8c1ea5374386c48217c16ee0ebf070b8332246870cf105c04f50e16a20d3096a1c256415323ab892a1c7ecc1ce60a4b053982dac5f053e4385b485da43ed2088f122e83be464872fed07254890e1d3220fc9e21c37e41b960bcb0fd9831cc2f66096b07258be0a7f073ddd07a94be0e6506378384ac826641ab20819042e4ce0e167a0c1291c1c28d414593d83862882ca25b070e430bea83bd24b070b8d041b4e60e1a6a09dc94c1c372c17961fb3063985ecc1c9632829341c3324750717a506424aa0e18e60af29941c2e043fd20d589e41c362414260cc904e28367c16be0cef158183be27e070ea31ac085f4a6e073a03054c8cee2760734c1058e4ac0e10321fe9148048c0e1426) (ReplayFast.packedGroup 6 0xb8b05e582fcc1c56081b05a58b6c416620d3104118bfdc1a8a39f697fbc362414260f51187b833241a4a0cd304c1820a4576e2ef704ac4e7de1b120d5904ec8334417120e90977bc27941ab20d990702837e41c3132f786938329c1d360c5b0623820ec6da138f785fe8be4460e930f7850982ff460ea0cab193e87ecc1286289c95bbcb88c1001337786c483c2c11161fb30639827cc1c160af306988f6dc1d113e778bcd8b74a5cef24c31d994d9de48ee0d58933bcf1dc12b13a7787a28c44c13cd327787a28c44c1c3d3c7797db8356258ef1fe918914d1de149a2066923bc2cc45a862f831ef185f041e3a0e1897dbc3a2413120861041082e02576f0c450722836644d6d3db78454833425b6f08c507a28223c151e1fb9072c886de1496379d07254bade173636b78bcd89cca4d6f0e19072c4eade2f66096b169b4cade10f22ae2915bc298c3fc53cb78bc68f4f2596f24d1046d4d2de1c260d6d0737828742f1a17d1103e4fcde11da0e2c979bc3a241312273786c485dc411e23c10999bc268c2f99233785b1833b414592d37842e820d417012537921b83032726f0b1d070982c8c1e4608ed06d68c90465b92637870983714178a0ed7074a823b41b5a178d1e4e490de47020c869c1bc20041ce20971072b825a42f1a1fad047682ecc65ba2241071648f5e3f420b809eebcb6c46e3a0b1a9aebcfa5c1a6125d79771833ea73af37d307094a75e79ae31d7918182a0c46f93ed7865583aac64fa1fb30739825ac1636081b1cde4f35e2f6a0bb504aa8bac249af3d4713238f2cc10b930d78bea8a40241af0d890fff8220419020a810ff08304414220f4906338259c17ce0817058b8325c132e1f9705008340418921fb91a4b4e95e19da0b65192bc2d8c1a6522579370827cc1be60bf30ff9891247d2e1fb30639839cc16e608ad0795825ac16360b2b07558286c3f8639bd18cb83c743fba2e8098cbc2174177a245a9f4bc27cc17e61ff3122487ecc1ce60b7304b588d22792f1fb3058d8b6c2692f0d4515f382ccc5b620b1b044d87ecc1ce609f30525834ac19560b6b1c20825641ab21fa704f4825a4442e085d0fde83a641dce0f450bc68c85c76d60e16990bc31b440cd22178bf4828f4103217671c3682b9c1e4a08c5062687e447e4e0f2d063685ed41c2d2be790138385c774e38410fd3825a450a224e7195985d9c70da09ad1bd38f89c1046081b07398252c1ab2081905738231440cd24e790348de9c5ece26a70bb3831b4534d2f678400825641ab20c9906368819c17ca08c507a282b9c1dce0de9074c85d9c11ce085d04b587ecc2fd61fc3062185f441372087b063d83a6c1b3608db04cd8b88c40b9206790918fe9e4bea3d2317004de9e580234a704734ee9e13e60bf30ff987ecc1ce60b7304b58252c14363c8c94d3c239c634f17d10fc88fa9e1a3a3ab104d84da9e56a63a9c9353c292c12961fb30739825ac1036244b042e4d29e10020f271d1e85e6c1dc20ae118484fc9e1a3a0c4705238251c1a8e0e9b06cd87e6c18b60ebb0bdd83b6c100e0e3904d88840c1d293e27841e8356412961f8d073982fcc11ce3841063c87e9c12d21f910be8826c4176638e09013cf91c1e3a0ddd195985d9c7a8e0f2d1e6387f74107a0d5905258252c16961fb3073982dcc1e56096b058d8206c1b561fc304da8e6f418693cc784118912410363841073987e9c1296096906ac82064189a1f9105738231417661fa31b304f51e528e08231fc88206c147a365094a3c7f74107a21110bda4f91e66f6176706d68e11a4c8f324705de85ef4594132478fe18c9f410360bb5073987ef449c1384785d98f01c420e1fc30bf587fac10360c1b050d87ecc18e60e7304b982dcc18560b8b04a5824ac3fe6095906ac8e10411ce0c99074c838643f4e386d077387de412d20a650bc685f441e8a37070fe98ac445e39370794ce85e6c17360d7b077d82de4100239e305c28e3841ac209b106c882702420f0bbd0bde825641c960b4b063982dcc16560dab1db54f01e10ba096b05b585dac3f660e7304b98382c1b160a4b06e5834ac195617eb044d8272c12b20d59041187f0c4df60e1894fdc31343f220b390bdd8366c148e0d1c937dc284c6ef60bb50bda8d3ec3f26094314c04d3ee14260ed3066982d5415e20df90444834141af1377b845682d54136a0cf514c04cdee19b20dad16dd82054192a2c0105938229c1b361f9b063d836ec3eb23fbb040d8286c1ce60b7304a587fcc12b238410473832643f4e17d1045c4feee3f86244b06218217411ce096b065c87ecc1932239096ddc284c41762ebb1cddc208c3f86244b04c1830cc7ad92ebb8fff85fac10361fb3073982eac1cd6096b04a58217412b21fbd0bde837d43ed920bb9385880ec56760be704cb87e5c61b52b3b930d884ec7276392b041187f0c1306363a9c9dc308c1dbe17ff1b2d484ee10ee0bf706078e16a6c772d9b121d8912c198a17e705c782e7c2ebe0adf11f5490ee10ba096b0fb58bf2c7965203b870987ffc1ada176d058b823dc14be0a7f047f8e4ac1046244b06418217456f2096b06b587ecc18e60a4b06558212c12b22f2b06cc82984136a0e8d052a820747f020d74986dc36241426365b07a485e5c14023c1b0bf587fac10361fb30639839cc12d60b2b04a583aac10ba09590fde8edaa6cb71fff130d8e16c44b609ff1bcd4896e6f3608570be7832fc47d5245b85aa826d270b71fff053382cdc1cee0ef717c58872a6f37392b041187f0c1906098306218e66c5b370a130fff8257c6c35399b84008e46c1c220911068882c442fce244b15bc8217419ce096b06b587ecc18e60a4b06558212c12b22f2b064c8279c1b320a650530836e4136a0e8d043d829541d360b070bba4e46e14263e1b11f582e3c6c353e1b850982e7c6c37244b1c0d4986e142617b1063b8283c72563c1b841187f0c489609831c0dc217412d60b6b0fd9839cc14960a2b044d835643f260ed9174548fae14262f8b10e58ecac14460e2304918364c5156)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8010708824441c820de1055855086121a0a0d055a8330af043080310e956086100226b304e082744f7824fc10686827b41dda32530be453f0610020ce10bb08d8442f220ab0bde0c2c741c260ac3043e968045df953c184008384cf38249c107088244417920b97062b826c4596e0f52bce0c30fc1e7e0abf3fa05270610020e1339609c3041ada176d057b82d3c1d5a0c1d062383a6c15360c8704e082744196a0a0cb960c2004163a0e13056e82c0c1e061ff70756823b4183a0c47074d82a6c190e09c104e882432e18360c107079fd02c1835f410fe79fd061d5a2440afa0c2004163a0e1321a082c8c1e460ead047683074188e2edd074d82a6c2f0e37fea1a0c20041c260f53146f8349c164e0ca711f1827041d360d9b062d827441ac208db049d820ec1362179114985b906163a0e1339c08337415ba0d03058183c0c12a60d5305cb87fdcb0816241840087eb41a3a39e3062383a6c15360c8704e0827442ec20e0cac20c20041d5a0d1d17008311c148e179b074d8366c17360ddb064383c1c13821f750bc885f2415a20aed04865ce061002698107088244413620edb0fcd8251ceb030ead068e556063f5a39e312808a3fc79fe3dbeb4c0c200499020cc10560829c412e20ec904e48383c163a1fad136085e6c170e08c706e687e8c17460db704ee8fb3c11e209bd042e8286461a14c8184008384cce020d6d0bb682d3c187e0e1d06238251c1d361f9b054d8321c1db609c104e8836c42ec20a0cb380c20041c26710105e285f142f1e1f9f196e8311c128e0e9b0fcd82a6c10f60edb04e0827441b620b61045c85ebad20308f10ff48c342e2030801058e998043f2a0855043785f441d5a25ef047682832cc0308012a0083504d4015a0187198330ad40332dd07568b804128e179b0fcd82d6c1db60f0f0be8837841b615401858e8384c73fe0b2307918a1f4100208ed07568b8042f360b9b04238dffe13820d6104964effe15861fad068e8391c2f360dc707138200c2fc539ff937f85f4452fa3dbf126f4fbfe136208b90fc887d624dff28ff143e4ebfe165a0d0d0719825f419853cff84008274417a209c118188f2fa51ff0801058e82b0c3f5a24991291834746ec225ef04e08311c128e09d106b085d841d361f9b0fe383b6c136217910be48d84413da0be50bb2834346266087d06614d1fe1a3a3d9106238251c1d361f9b06ed83b6c6f7f0db105d882b4448212bbf8fac85f241aca08b89edfc2004188e31bf074d835844d0129bf85c1835d2637f0c4704a383a6c3f360ddb076d826c42f2217c906b28d842797f0a9b05cd83a6c2f3608db05838311c2fb617c90bc88f2c4136217f5070e4acfe1a963112999fc362477be0989074487dc47dd2303f1b1182e047d021fb306b9832a414960a2b0bf582dcc13ca0d590fb583b64124a17e91d458370a607f0d8904308202412b20cc913c48292a77bf0e0b058587ecc12e617b304b58352c17020d5904ac85fa46d8521df8be88fb7e13620edb0fcd8251c76213adf878687f54176932df85d8836c413a2275c966fc3a6c188e24df86d68920271bf0dad068e4a37e15360b9b124c83a6c2f3608db061d82c1c188e17db07938b0041c3a09ed0be485e44136231310bfa8333479612e5f8fac822e26cbf17b306b987ecc16e60a4b0fb58356412b20819175e4917e10763761062d8329c5801205f870985f6c1c8e388106b682072773f17d118b64ae7e10020975073a8335479f92d9f84008a28c1639259f862183ae2733f0959054c8ca0a633f17b306b987ecc16e60a4b0bf587dac5cf20d58994fc7ecc1ce617b306858252c4ced249f879e83c62713f2e69144fcdc0c7bc5309f870388a3a413f0d9b0fc38bc7e11da23829b8fc25ac163639bc9d8fc5f042f420b80998fc3c2c19160a8b0fd9839cc16e60a4b0bf582dac19362e1e9f0fc280c45712e1f96d887f0c1046388d15aa4a87e10020b1d073a825d4126a0e35046a8f44c1381281f9e84829d2603f0b31069885ebc18f20e2f16678d8bc575e1fb3131485fac5bdf08231cf78284a4bdf276106434e7be6f5e38d094f7c2c74118e0e2719fe8930c11c6332906094ebbe1bb617db041d83a6c2f360c5b06138231c67fa0ca712618a4ca41df1f8d1fb7c948c4d8224c313b7c5e6c1c0e2a8e95b7c31d4137208d507a1827725adf20af12c682cc41a6226af07a882d44679e262912378390c737a085d15bc8206c17020e7304a58d0c248df1fc31f3e8206c17020e730be0899425f5f2761043d4debe3f86082305218d8a2575f089b064d839cc16e60a73054589f3a4b5f0d89050987f0c10460ad906ec82764693a09e49357c2c6c1e36089b0fd9831cc1ce60d8b05258212c14e60b6b13148d9da415f392f1f97cb6c41636089b064d87ecc1ce60b7304f9829cc15160b3113e7834c2725f3ba70598834c46c5e262919598e62a6c5f0b6b0fb5839cc16e60c8b06b989f3a785f2d4304ac8d0be1d322b789217c2c6c11361fb307398292c14e60b6b13148be0a4f9f0d89054883244625933cf86c482dac3ed60e7305b98322c1ae60cc91f8082e02439f08a9148a4fb3e12d60b6b0fb587ecc1ce60b7307058322c1ae62f369667c2cc41a620a910648894b2519f0b1d070982e8c1346268897a7c381c5a45374f96588391a4e9f1f8d129189b044932179b07038f23a5a9f0e1306098204c134624b094a7c384c19da0aed07a985f2413463ddc9327c3b541d993a4f87aa83b32549f0e1304d982acc1ea53c4f847a8e13c160e24d116004e13e1a3a3f81047a4c13e13120e89139b82e846e3a0f0a93c7c209413c93b8f93148ee9c12d61f6b069887ecc16e60e0b06b98a63e51a20f0898c7c2c74146a08ed063a828b411aa3e129d47c930c551f0f551947c28d418e9228f87aa8f172791f0801058e825d41cea08d5066a8858c13b9208f874689b042f360b5b1387c20042fc2178105f04cc3e4a462e769187c26d419560aab0755836ac3f660c73073982dcc19e60f0b0fc582c6c11e6) (ReplayFast.packedGroup 6 0xf5304ee8230c1372177d05f6834cadc130b1d22d88384aec134bb10fff95484b2e20caf2bb8993c410025809043d839ec1d361f9b046d82cec13620e210bc89fc842f920d6138d856026100263f123f8826c41c427f2105b09528411720e950fac8a93c1b761f9b045351fc611b60edb074d87e6c1a4e1ffb152783a52c7e30801058e8384cade209b1046d8336c1d360d9b075d82d1c1a4e4ca1078387d6416c20eb93f9083d0c11860b2104ee942841ea556f184008384c3ffe0f1107109fc8416c208b904dc82d643eb208c32d30836ec17de1f9b065298a82c9e3080106ed82f6c3fb60e9b06cd87e6c11b60c7b06dd826c43eb20e21045c82d84fe41577186c487ffc174a0a65044f8bc4ccae20c0906648389413ca0a2b071587ecc1ce617b304a58bcaacae332e907448fca45e55597184008384c3f2209b1046d8336c1db60e9b06cd87e6c1bb60e3b065d821ec1a4e0da7051d822ec2f760f07075387feca0e20de5040a8359416ca17c907a987e0c2fa60b29385082ce4154217f9044c541c61c262a4f074a82a941d4a17c907a987fb411861fa90699826e46fda0d85115e52ec63ffe0f4504628227c17de7db197898d97c7d9e4db198898352c12e60b0b179b516c61d720f43046182774e1420f52b8d8c5fb43f5151b18bb882622c3630a69043485f22fd6309690bc683514c1614eb1966f82a6aed63179b2b58c391c49bd66b184008358416c21f84ad58c9b044932245f12f7834742f360c4705238251c1c4e0e9b06cd87e6c3f8e0a3b0be383b6cf12168b1840082c743f2a085533b0582c69a621fe106338259c17ce0817058b8265c3f2e0ead2998824541d660db33428974c2a6630d1d183495584bcc208e6ae98c3254e8a22c00a698c2004a46244310764827243fee0e0f042082504dc620815064a83acc1b6653c0af18cc69c196d6e318756928c44d82179b05ad837841d6e17d11c70836c294630a79075b5c8c62fa23ea6a918c20041c22091106e482f24172e0c5737908fb7cc8630a790673510c63f727fd0bc18c3a6c1b360c8705a383c1c121a1f7507a18bcf2ffa308010709913441ada176d05a982d3c187e0b7f04298314ca5a20e1d06238291c128e0e9b06cd87e6c15360c870fe383c1c2f8e0edb3f68989441cde17d10506826c42ec221d0bf68c2c7415860a79073c9eb4416ea1f75065e8210af5a30801056182e441e62542104e054b46102a0c952e6883ab418395cd184a387e6c1db60e6f29e085f44ccc144d1840099944198a0b8f05cf85d7c15be5e5132a882054192a2c01069382c9c1e4e0ca705d783a6c1b36179b062d85f4411b6093b05cd820ec13620b910bc88270472c217c8b2a8c3ab41a3a0baf053c97982d2a31fe30bcc8962ae2a30b1d16e982d8c74ae087d177e579469ca20a7905d753946aac2745116009d602cca30bb32dc8519461a4e0ca711e883a6c18b608db041d8defac4a30c4704a383a6c3f360a9b076d8ec72e8a30d27065383a6c18b608db041d8f242d0a3080107098917c1ea627810693827b41d3617c9061d85e44de420b2904e882484fe415b91bac88353c1cbe083f07569f642c7230b0b05a5899dafb230d1d2ec8caacc73c65e6105375d646d3220b37043b839dc1d5a4960acc8c29e44ef96991b3489464414f217aea8c8c98dc118a0f4505778387c6cbe5ca1050482a6457a16691a07083ab4163a0ac32a0885f94142a0d15053c839e4912209cf0fe7825743eba26c10bcd8371cf0417891ac1098c4417225210a448c2dbce222250106238291c1c8e0947074d8366c2f361f9b054d8376c190e1fc7051d85f1c1c4e5311876d98c464d7a69112c1082e4410020ab105e8827442f9209c1059483a84789d69119ac08f38465817111865889404188e0a4707238251c1d360d9b0bcd87e6c15360ddb064387f1c2f8e0e27076d94846100226bd2c1082c841242384f15288d60479c15411840082c741c265fe1056e8340c16060f031cf19890417220b211c2757f8610027de10fe7831041a8226c1122f834742f36094705ad87e6c1db60de11e4850f86154a0e38bef0c2c741c2639e33cf08348c16460a5d05ae8effaf3c326c112918917c1a3a179b06238291c128e5e6105c383a6c1b361f9b0693828ec1e0e17c7076d9ab8610020b1d05618a3fc172209d504908e13c13620b7515288ccdc117a0bd10bfa87fd47066385d042185f241bca2e02a070c2004163a1f95042a83cfc157e0ead33b0d6884e6c1476187868fb5cc14229d7186b82ed2e6c3245f12f785f2417a209ed05065758611ea08bd1e70535862fe209d50be655586188e0947074d87e6c1db65aa0b4b0d79841a39496186c487ec410e20c7105fb8303c5ec55e618be897a82dcc30801058e87e5418aa3888b330c2e441361466185f485fa452015a618412837a41ab22d8905ec549862fa25ea12a3083a6c1bb60e1d04f68904443bd546184008236c160e0aa704d882e442f221f913f9082d84b7420b2704538329c1b361f9b062d831ec1b76083b15df56e86163a0e13070e83bb413da0f530be482f6c2fb61fdb06cd85e6c3f360c7b0463836ec3eb20ab9045c82fd41e860de504ee8ff84537d5ea184a38f6fc3f360b91076d826c2cd430e19078e83662f5430a79063756a861b620bb105c885e446e7a0800b150c229c1ea542a186b287ea2f9430a650bc25728617020dc13720532861d76087b172f552861bf61ffb074d87e6c1d76087b076d8fbfae1433fe12850c2e0c11e960a187868fb5c75bd7f219fe882002be432faf045c5bc86192a2c01165b826c2ae4308ed126f828d44a6d7b2184ed8211c11da2f1f07169f48419c60bd106845f48611da36bd126f5b486146a3836a690caddc413e099aaa90cb6c41636089b0fd9839cc1c160a4b0539899daa2430a3505065848649863c8ea090c3474188e0e47074d85e6c15364220ab10caddc44660b9aa310caddc4986274ead10c5e445a416a21853c8b272944317ad1360892642f36422195bb8c27af843)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80f052b821e41a8a4960ad5cc3234656d6ab986a2922e295730d8906468d75c7d2e22e31be482cc417123f01041491d8411120ba105c08334455060872a45cc284cb4720e93065f83274133a0d130449838dc10f249c9231c87efc191a6de90fd985ecc1e1609eb349c82e04cfb24e3904858342c17860c73073982bac17e62ccf06c15a4e61b12279114f08df842f6a08a90755833241ce63bbca71cd9f6473fa0d0b117089b828c732523126189acab4730a13201c8280c1c060b3f061b821e4d872330f05df5b0e6191a0bc3040d883b41ce6279118765e0e63f8223d6ac1cc3c2c19161fb307398292c4625603986468935a80731fb921ec5ff661b120cc904488fc041462088d066859f661b120989074482e8410c2303f04ac820a4b0b2094aa1ecd31641bae0f572e6c87de47d9e6a69066b82994d2027ed907448cba416160b8104b98352c6f057ed98ff899b6410c2303f04ac85dc4415166d985c085ecc4d821fb30bcd8292c1af60efb04ac82de419320b84ae6cc2004163a08d729ac837044d821fa30bcd82e6c170e0e2719608270418261fe3059e834746ec21fd112b583b34188e0bf1074d85f243f9a082d071d90a82a6b375590bd987ecc1c16098906b887e8c4ad57559a05482e04c4b20e89048582c2c77be0c7304b98dfa416ae0b8b06a5826ac1e4a0d5904ac8c44c1c320a61066b828f414ca0db5074a8e1e417ad625985048335c19c626c10fd1892f298b349c92a90911645ade7858a22cc2234f0b35419242c561661ce60bf30518521661b120a13314c8382c12160d0b058587ecc18e60e7304b985ecc19e61f8b04b5827ac11e60b8b057582fcc1c560d4b18898356412b27319374c830042f82343105f483664146217bd06688370c15520d832f4cc3b4c13c96e9985098ef7c17020e1904cc85e84107a0a3106e183a441a860a331b5258a6613120e89378c85ecc10e60a730fd9831cc1ce60d8b05258212c19160d5904ac97464104208611f748ccfccd416f19933b8292c12961fb3073983c2c17e65d19270c833c4a8d1731986c482184170217c11edb828c2ba330d8904c483a248c321fb30bd9899dc1c96094b0639839cc18160bf3270c833241de208a905e0828c29c330d89041482dc451a20a30a30cc362413e6080b0525899dc1ab2095904398208410c20c73077882bcc17122d14aa0cc36247d9e72693bf4826241d12177104788c0fc17023e810bd9822a419521fb313525dfa61c160b0b0fd9825cc2f660d4b17c15afa610020a4105a089b04c7d3179b05ad8381c13c276e8b6f4c362413e60e0b0598834c413120e89041482f04174208a91f40547a62f460da31fe9507a62fd60a1b0fd982dcc3fe62ccebb74c2004163a17950fca829d417bd5ae9840082c741d8208e9067482ba41dd20b3705c78353c1d9e17cf0620835041aae087906a29fea4c6d217e5050a9bda4e4d27f698787831e41a1d6f698647881b41e1e2e1537d483a3c13da0831068e995c4188e1ff1162058da692d245691f679a9a41e1e0e8f053283a5445120dfaa2b4c323c4d82179b047d8b51292d30de532348323c7d9e26c10bcd83becd4d20e8f05c287fc41d1232e905858ab845f056a6997898d97c9b61726986f48356461a22b550525823c43f663bdf0bd98bcdaa8d3303f05c0591a61c260ca5068e8bebc188e0e9b069383d4c1e1e40698461832e2ff5309e1161082d6adf530d1d13608311c2f360e9b047d83bec1a4e2328b5d4c2004163a0c31369497aa419d20ae906a08293c149a3a99139985e6c13b60f0f0be89faa41aca0a6506848c6fc49bd41a985328a222fd5317d12f9057aa610020b1d339487e5410aa0c5505a08dd4c17be27330bcd9ec82e553096b04a58c44ac553095906ac82a641d322b02b654c200412b23113064c8347c14ca72291db0835841d3609c12650836447d4d40a984b587ecc1c160a4b133b53ca618de0a792a1455ca66566392ab394d2ca42f1a7aa106379a5845ef94b29852692882e6532eb715bb54ca614f22f7cb194c5e6c1c0e08c712618b67ada531fff075a920a410ae0a0f0be783b7c197e08ff04ff825a461d26e28b094c7e8c6e514129862689b02fc530c131c618204adc530bb306d6968a45ef95629858e8338c76462af116e9568a62f1a4c28b514c347464a62da0b914c29945e523b61177e83a6c2ec62b531b08530a649be5e610bb7550a6189a24991d2e510a619c669511d91560a6189a1f911fae520a614261fff28e48280c1c060e9706cb837dc2fee0ecf0faf82cfc1afe0aff04b487ee45cd20d6f06a282eccf3920bc30bf58206c3f660e730bd98342c1d56296abce4c2c341d5a69611cf1527262fd6329f040d547263ffe7eb1077f837fc192e0a97077b827dc119e095f06af838fc18fe0a7f0fdc98b24a5930a7904b758b26e31250c8a164c5e6c14f57cc984ee973261e860e7d04dc53326163a0e130fac932841d7208c306be83d4c13ba08631c9854326a8927f49042292ec2fe930d452a908935c161a7349196f91fc43ffe096f0be895dc4b2e20caeb9a4c20041b121fff0ff2986c41bb60bdb0bed87f6c1d360d9b0bcd87e6c11b60c7b05cd836ec12de17d1075887e4417220caf0fac8270411720da105cc83264113e09591789995c418120a4b06a5833243f6609730bd982c2c68b95449860a838541bca0d4504c6919441c261fff196f8236c1d360ddb075d825bccb1217d12cb883d4c195e4ca106528269419320bef0be4825641bd20f2906a58ad5412e62a810585946c2cb131fff04b785f4411863b9f2cb887d62e3131fff3344825bac3130d210602506261a4e0ca7074d8316c1bf6083b30d883a52cd130d45040082c743ffe17d104c69d824152a1fe5070a822c4c3620ddb05ed85f6c3fb6083b074d8366c2f361f9b062d82eec160e0aa7063d82e9c118e0dbb06539b8243eb27909059c827a41a420d5918689fc8414960da105b087ecc137217b307a182e0413ba08f1068c82fbaf2130b1d070987e0c2f06) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5395937082cc4812a0f1d05de826d43f820b54bacac362414260d15046283d14ce2a0e6d04b6839fc16260c9304f782c7c6cbe38d3041187f0c9e2a0a4b07258252c16961fb30639839cc16e60f4b0795827ac15960b2b057582fcc1b562f7d0beb89b84812a0f1d05de826d42eb229fd05aa50256b6ca39fd0fee8b3f413694f1584ac8e7742f7a5678b38ad6854193e08ef12c69f454962b17b31f3e8ade43f6617bd11c85f45671a608230fe18320c1886561505a582dcc1b562f7d04768335c4dc20b3104a883c441d1a25ef1c278343414aa2040ab0ac356412b27e8517be8335ab42b72e5337297054113a0e9d2db283564d64a0958ae0ac362414262f132fc28f94cfdca0a4b07258252c1a960b4b0fd9831cc1ce6097305b983cac12d609eb074582cac1c56081b0585836ac737a082322f283c74177a3a8b18cb826d41da60ad3061087f044c8238b0a2f2c284cb6ca0d430fee828cc1066369304da8282418697ee586ac825641d320a9915818bdf411ad66e58bd987ecc149617eb04ac888c4685d72e5a67285ecc3f6609f3052585fac44623c2ea672c3624aeca0a4b04a58352c3f660e7304b983c2c17e60b0b137082cc452ca252d066482f0450260f08abb2c356412b22d4335928ee9ab6cb0a4b04a587ecc1ce6096b040d888c410b97d6585098288c1c46092307498264c1b260c9d04ce8344c11261fbf05d99d694191a176f2d32823141e8a081f074f8a2acc4ca4b8512188e67ab4cb5da504d7831e4b0ca42653132dba142f654265a5c2839cc12962d4306f987fcc18e60b7305758286cad095865bbd292e141ce6178b06258252c1ab20959064c8366418026f24bbd2c5ecc10e61fb30639827cc149617eb0425837ac4dc209590fe18e7f41b315da59455907a445d6081ebad2c38dc61d22f7cb2d2c3624c14a179b06bd823ec1c4e2dd328529b2941d3e1779040f82a64894a0b810439829cc18e60e730fe58322cc54a0b090bb889a0ac54b0f0906fc83024184a3080b652c2c743f460f252a52ccb041e7a3512a252c27a43fd2081f0fd18980a914b0a990504883f2a14b0a6515c5582962fb60f2704d38a53c43c56f2585c08386415321f79074f8299419c63d9d36925ac96118a0f450bf78b1dc193d6325879290c96734229eebe92cc44c5f0608eeb692c5f6c2ff60e47079383a546c3a17c905768878ad24b095906ac8326413d209b9059c825441e220e30b712dd3e419a14e258fd9839cc12e617b304a585fccb44b09593f4283562944b0bb335d499a12a44b1f8d140f58896af8a4225b0e2834c416a20f5119e79bf143f6617eb0fe18e6f41c860f1b064d8217418e60b7318eb82bcc151675c4b7e2c5ecc19e60f0b3ae255f1611662db1118182c6c1e360c9b0fd9831cc16e609f3057982a2c1a620b5107a89d716ffb20b80aae2c3114ad8965c5877293d145b620b1b044d87ecc1ce60a7327625871613e61ff30fd982dcc143674f8a762c27cc195650c4ab62cd75c7d2e50c5065582aac1d560dab193e87ecc18e60e7305b987e2c12d60b8b040d82d2c104670c5078e820f41cb217a106cc5c316611a3a02a862c5ed4b70a0bb4a062c284c4b1a1f93105789aba9e8b0d890bc48217c796649452aa287ecc2f6669853b228252c16960e7305b982fcc1b560b310fe085ed2aa8b1f7304f98292c19560b311c0183a42928b36393b2285ecc3f660a4b065583564176a17e9373c5d916d30a0b8104a582d2c1ce60b7305f9836ac72d97245926b89634415e26af16d85f1161b12082506f48356456aa094b0664839cc10ca33d0ac22c36243f92404506648343c2f4a278ea022c2944cf097f8584528c1c2bf0b0b1b13898226a9f0b0a130412837a48f096785855282ca28f0b09e51caa8d7d2b70b0b313c1c834c2970b0ef305f98322c1dd60beb040d82cc41a6227cf06c182f0c73fa0d4305c08ee24ffb1698586ac82564fd0a0bf3073983aac7e657e8585988ec7c1a616e858fd9833ac2fd6568586c18208acd0b0a133f7c82114de0a099306c98203c1c6e087907a2823141d3e081f348096214733e0b8106a5886c4cfb158858bd9829cc65d21fb30739830241c160c8b28d88c202de0b1fb9208282c344d82179b07038231cd20a5305059b839dc92c15305a18282b5cb0094305864695414f20a0b8f05cf8ea3c10bd550586a7820fc751e0ebebc82d2724aa424458b482c3b3c167e0c3706468ea3c177d410585099e81414060e0306fb830dc178617eb110898be2f40b0d890509910141d8a09c50fdb83d14118a0a1f06778d97cd2020b81050482a6460d94405a8fc98014b00b17d707a28231419ae7db1046b58016bbf257f933fc9b7a43f6617b3317c9e162aff376f933fcc3d14118a0b1f04f78d97cd202399f05c08352c141209731574577e69bf279f93b7c537e6f3f26de90fd985eccc5f274f8bcfcc3d14118a0b1f04f79a40489f151f9859b839dc1d1a4960bf7cc3a34d1f15ef984a28c13c66ee2f36bb7ccb6c468226de8b37cc5ecc1ae61fb305b9832ac2fd61f6b1f0154be63f1a0a4eb17cc206c14360e7305b98342c3fe654f8ba7ccdc7c3f8554f98744971e4131144f99b2f884b47a860b80b47cd6ba4ccf26eb90fbb820fc1cfe177f0beb821e4aef20c8d3dbc55de61a8a65b939bc9ede6a3720ebeadbcc231c1c4e32a2a5bcc391c71bd73799e5985ed4176a26c113c885e6cdcf20ddd051e8cb041ab230d10fd18292c129609ef0fd9839ccefd217b305f9971e41d116e79842e8eadc3f7a3790ab3cca1cc10b9667986c48284c158a0ec504e287edc173e0b5f066f82b5c10f27478ae3cc2cc41a620bc114685d1e6a372085f064689b042f360e2706a28f2cc5ba665b90bda82ed4d7720a6304f18338c65820a1f06ee821743f7a2de904425aee63fc62efd0651826f410ba0a3d06ac8392c3f460c73067782f2c13f165b98655826ac1b561fb304b982dcc2f666390a8dccb084fd7161b9840082484c3117eb984638930c5ba56eb9b55c839dc1bee) (ReplayFast.packedGroup 6 0xd6d0bb6839bc115e081d06239e0c4148d556d9c408376c8adb0e9b062389a2ab2db5cc9058e5a5b6163a0e13068182c0c1e060d5305d99feb45222466ca736c230c1a65766da8a683d4aacdb0cc910e783a428cdb0801047682074188e0a47074d8366c190e0f07060687dd41aea0cb5065082702a8db08ad2c36591b640be26c0a236d5eb48449786d8fc685efab0db22e3337c97be49571706d85d987f8c1c4e179b3fd6c391c40be0d1cb7d6ce93cb25a0986bbd6c35145add57adaad68f122cf5b0801058e85e543f2a0c3f079f9489417bd53ad86cd83d1ac75b7245337c95712fb5b0a7d0696576b61e6608b3077290312eb5b1fff04b7556b612d61fb304f99b2b2f35b0bfd3256566b6134622b6b4d6cdb8c15463c42b8d6cf87c142551ad96d890314bf0a0cd6bf56c284c14460a1304918207c515609aeb356c2c74134632c10ff182cf43f9a0eccb956c2c741746338305e650ab62fca3610be56dfac4146d5cadbf5883b5ad95b0d311dc482d44679d54adbf58824dac95b0d89046483a5c2f2e20d6b456c2004163a0e130561835842ec23afebf96c2c741c260ac304238371c1c4e0813069e8200c1aba0a7d0596833b413463ed0b196c7f8c44660e26be96c2ecc5efa08ed064a83454123a0e470bcd8389c4d79592d874d85e1c5e3d492d8bcd8211c5e3d512d847e85f8ac25b1fff064694b24106d5e2d86c4900b43f62087106a482d241bee080f070082c0410920b7705d9988b6b85a0a571d718bdf2b85b0c8d07848895c1c160d0b0fd9839cc19e6081b37125a0b614260cd92b948cacc737620baa016df594e7997fcd847683a344f016fcd87098379416ca3a9d170183d4c14a234e10fc182b34709d73cd86c48284c15c60bb33e6682b141d8a085f24e682b5c2f1a26c1124c85e6c1c4e7ecca4e6c323413ca0a2b07159389412557ecd856b8347468fe0c4705238251c2fca0a15068a829e41cf20e9b06cd87e6c1bb60c872bc65f3368aea0b0d226682efc191a0c3717348bdf2899b0a1307099ee34191a2faf1291985341a2a0be5060a823141e8a277d046b85f5c1eae0cd7131e83474bf0a29e306238291c1d360d9b075d8369c1d4e514d07a98234c134634e10fc982d5c99927c45041889112a29b08c31d2b58536493226c10bcd82e1c1c4e6c4d13be966441a3a29e312f785f94142a0e7906238291c128e0e9b06cd87e6caf196c4d870983d5c4c7a0d1d04768311c1d360e3b06d39c544d4520f5306b2820c413461fa9196087f8c105a264eabc6c7f1c147617c729885ee361d7e6b0d04de83c7414261fff0637935d417ae26c10bcd83474188e0e9b06938369cb61a0d1f178997e141d32095905258392c12960d4b0fd9831cc1ce609730bd983b2c3f56096b0595821ac17e60e2b040d82c2c14d60aad072695c341b86688d04f283b4c3f260e63387a5a23614261fa50bd287e4cdf8a3743066982b4c18021f7106aa82d32ae1b0e1306218ea2c74ae2d80ad86c3d1476456b0d840082c74d01a5b65042e8356412b2096b06b587dac13d21fb3063982dcc13e60e0b0579835cc18de4d7505eb89b04111a73190bcd8948c49320d1d07848396c1c4e0c4706b8820841d360b8106938369c1b4217a1054c8270414620d1f0788826841baa55f504ee5a0361bba6ff506ac820641dde08c5136085e6c67456ff585258392c12960d4b0fd9831cc1ce609730bd983c2c1d9609eb058d82f2c17e60e2b040d82c2c14d651f4aafac384c1e8a08e319608204c69a60965077688382a3eb0b1d0509831bc9aea0bd71360822342f360d1d12918311c148e09dd074d8366c1a4e0ea7207a8370c1a860a33041987f4c13ca70f5068f83d1414ca08e30bcc8e9c45d3970f59b498d64c14126fc4a07ac284c1c260c83054185f741d061f93059787f4c18f20f5307528be24aaea0eef068f8ef7413ca0c251ac98dd0a9aeb0a79171e89202aaeb0f4505328da9a8aeb0d8905099b4d41d7e0bbf12c69e6d4633e6db5195982cbcd0ea0a4b04a58352c3f660e7304b983c2c16360e2b040d82c2c3f863d0122da87e4c17ae0a330598834c413ca0a291ba18873c4a59687586ac825645c26343104f4820f410320d1f05c08208c53960eef04308206c1e4a0c6f0739831e414ca0d0b106883c241ae21fa306025b6d6b6ca0d5904ac9fa1417ae45b5a994831baf36b0f1d2a5a87f0c7cfa17eb0ff58206cae521fb30639839cc18de0b2f0fc5825ac1716094b063c8356412b23113123b8870c1a3e0bd714e583bbc14ca0f251e5b552d61b120a130bde8290c12b20a4b04a58352c3f660e7304b985ecc1e160c2b04b5838ac10360b0b1d458208c1da64f2904f282f5c16620d3105548319452ca3742b69ac22b414267595251a82e4c113a0e9d111896d942fd61feb050d8356412b21fb3063982dcc2f661f8b05c587fccfd0a6a35061b568d61cf25828b51ace27c5ef94a3586c48284ce1aa0d5904ac9df541cda096d05898324cdfaa09bd0bde83a643f860b1f053795ca414ca3b23079785e6c18f26d24b7eacc67ccdaa5678bbeac284ca9aa319f356a99b5410ba096b06b582dac3f660c7307398382c14560d2b065585fac109608ab044d8208cedaa09b5053095b5417020c3504108250c1e121f93058297a62edab0a2105aa55b5614c20d98b36ac20f4147a0c1918548e3dad5ab3e530fe18c9f42fd61fb30fc5825ac1b32085d0530828f4136954d58bde87ef413323e7d193e826d414420b80b86ac292c1c96094b06a582d2c3f660c730739825cc16e60f0b04c583b2c18560f2b04b5827ac16360e8b059582fcc1c56081b0585836ac10461fc33dca8b7bce9f24155052194954a72a37e93c2a505561b120a132db28350c3fba0a330619826d413ca0c350fd0831841e120ea912885495614260f1d05de8290c7516319704da83b4c184209e5132083192f0ab0a132e0a917943ef20f1d074c82ef412f23a8b18cb8b674136a0ed30569830843f820e28bdcac284c192653950beb8aacc5ef9))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25ef33e1c23b4a24147c386c482e241aa26682b5e1db4a41bad4bc3875692892e7870bfd042f54f0ef35a0e16b1e1c304c760671c2bee1c2c6c1e36089b0fd9831cc1ce60a4b042582dac1ab209592dfe83662e3870b1d0561827745eba0802bf61c21e44dc15ec384098304c3ec60b63146755b0e2f1a0e56b361c2ff43f7d46c396e99cab413ba1f633ed652b0ea14a0baeb961c7d7cc48552c3b6528207cf68648c306ac82564733e17b30fd98382c1b9617eb04118320ccb4948c385258392c1a961fb30639825cc2f660f0b0be582f2c161662a524528994af6870ce52aa18e67c14960e4b06a587ecc18e60973078585f2c17960b0b20a15550e2f660873053987ecc18e60e7307058372c3f960c8b20a1ca3a4c5497e439b2f98aa414960e4b0fd9831cc2f960bcb070d9a6b411e20b0905c082a641e09624385ce9c6b41a8a17eb040d87ecc1ce62dd30bd98252c1ab2095930218327c80862f2b05575810ea14a0d6ea021c327cd94a0a9914ee85fba9f070b1d06d183294a9496783858e87d8c62057b83871083942b7070d89050987ffc14da0e6d04b68345c1e2e0cf706a78397c2fbe083f063f839fc12fe177f0fbf87e241c920c933d8192a0c1d7d7e8385c083a442f420a30a741c2584d15976838bf482fa45d8566838748828c28d070a952ab65ea0e4ede646cad41c25a442456a83843c953e2950709ad24415ca0e162a3aef1c4058a0e7102428386ed85f6c10760e9b0bcd8316c184e08c706538e4caf107249925bc8addcc6514883af818d1447edd50838bcd8381c118e3a8ebf81c930c631d5f03854a8e2041bb60e9b06238d1444d15470392618e4caf6070eb5203e85f5c12d20bb3268182c3417fa7eb107969764449014d038fdc82eccdefa0bfd3f5883cb4b4060845068a823141e8a09ef058f8d97c17020da104008313414de249904e082e44e4615a0386a29600c12d61f6b0fd982dcc14de0a4b06b98256417020a99058f89ccc2f360e2728525600ea7fa1fb30525832ac1ab2095904f496ff48ffa09bd074c82c7c4e66179b1d9151ff65606466136be56ff614c2099904da828f410b953fd8bd985dcc19e60b8106d0833d410020b1d056185e3443a62733175b8cb7411da179b04e08311c148e084706e38389c1d360d9b051d83c1c2f8e68fd06ee8200c65820c7d045a821f413460b9104ea828b470ba08f50466837942fca6911202288482d1fb085d1d5b826f413323b23058f8282411a20e60b7bec370417fa7eb1079696df41a2a0c4d2ac056df6f2fa096b0fd98292c1a8a0d5904f482fa43fd26d7d8797827bc1cf21f91062683c947e4d797d86a2929f410ba09bd1b5b8200417360e27177e8270416c6178d196e9a8a464a60c470484956041d3642aca53ec20041bba09551a188392c18e608eb062689b044932179b04e08b74c65820ca304f18e48cfe5a0f2f06b0968d280fb0c31043c83234c6ba0f2d0656822b417660bfd281e830041a8a363907979c4f4db7a1fb304f98292c59016dbd8bd9833cc14160bab04b59a2f41ce60bf3040d834c416627f3d0fe082f042f821fe51c408356417b617db07258352c16960d9b0bcd831cc12e60b73057d8b74c17960b0b06d583c24136a1ff12b149b29419a2643d04f75a2f61a16094b06ac8c44c10420e0907845fcf616621fc105e085f041ab20e4b04a582d2c18e60e7305b982f2c10360dab04da833445b06643d042e827bc1bba1fa3196085e6c2fb60e4707938269c73ad713d846283d1413de0b1f047887fa4530662a91b2f8292c12960b4b1c6987ecc1ce60b73067982eac12d60bf306d5834c416621fc104da83344c87b2d83057a8217417861fc30bee82b9417f1503d86a297b74162a08c507a2827bc163e212d31548d97c1a620a4b072582d2c170208ed0fd9831cc16e61fa10bd082e842f96091b0595836ac136a21e30bcd82d6c4e1e73cd067283a1412c60f1d05aa57b761c265f5d0fd985ecc2f960b810537823b41d1a646d040e85e6c188e0b5b05c38389c5ba66a9d074d89c3ca14a388106938369ce79a0b1f28a68339415320a0907a9966b41d095f5d8fb9827cc149617eb069882cc412b20d59074885e8413b246610bde82f0ac6bb0d4505fe996e4796649450bda9a274aa89555d86a282ff4e35a17eb0ff58206c14361fb30639839cc16e61f8b05c58252c3fe6289ebb2ec284c1c26509d07118248c2f9e0edf065f823fc2ffe0bb306a282ff4893a0f2d0bb7991b42f360b8704638389c9b3a0b1505f283054118a0d1d3f568311c148e0e9b06cd8349c1b4e0ea73ece9ae74b73b3dd307a95ae76163a0ced05b1834cc16862f010bf15f6761c260be31a709d9b29b3b0e1328528b74c1d3e2cad04d7831e4d53a3881068e8311c148e0d47074d8366c18b60d2706d3828ec1d4e080738a89bf347d396a9d87098376c17b6083b074d8366c18b60c4705d38329c103a7151335683d4a893b65b936f485ed4d13b1fb313c885eccec89509d86c49c47419ca0ae507728b6c47e5e3dd711d282c6c1e36089b064d82cc43f660c73073982dcc3ee60e0b057982dac15163c49311299476923a0b89041483344d23b0ba1078452476acda0d88b88ed11b4b43a0bb3138782d6c1a8a0bfd0bcd980e41c8e0f2d1345518764d163e7707235687610020b1d31f69ebb419d20ae90bc782d3c139e0f0f05d99907418f273ecb20ede7b417fa08ed040e8311c148e0e9b06cd8376c10f60d27051d83a9c71026bed045c832e412a20c431bde89b82d7db0be537e69cfb61a1e0d451c9758fb610020b1d0fca8215418aa1f9f05a0821bc176659ed3cf6c3cb4ddd959edbfd685e6c13b6084737308fcdc9dda0ce3041883422dddb0bfd2c3653bb6dcc23f373e908338c13520d08bd76c2c741c260d4512c682ff4725e63ad069882cc41e5a095107889a5b4b6da0dc505e285f142f5e301f0717823b41766081d06238291c1d360d9b043d8321c168e17bb1ef08bcf41a715b6d85d99cdb4aada402cb9b6c2c741c26) (ReplayFast.packedGroup 6 0x5f0b857882a8ade171fb9358583b945b620b1b0fd98292c6bc55b0b8bc6836c2d617477324859c42c1a8a35e304a5839cc17e60e2b040d8e1a4191a0b310698896bc121e0c7905875242e108a2db6b885d1fcc12ae4e0b058683ab473c6526105875382e1a8a35e305258392c12961fb30639839cc16360bcb07158206c3f860823367985e341d5a26c10bcd8389c14262dd32ff98334c13060ed30487827e4111e6129365257fce14261f930587828cc4c264429054751fce191a0e5905258392c12960d4b0fd9831cc1ce60973078582c6c11e60bf307158206c16160b3106988208c1e2209510641836241a8a25af04879b3cc95e60e9506fd83a6c168e6af336d98c342d5e70f2d227952bce1b121fc507928f90c13ca0829055483322d9e70a1305d2827941da62d530fc9513ce163a0e9506fd82fec2ff60e9b06cd85e6c1d76087b0bdd8b74c16720d39079e9f32411b14773858e87f941c2a0b15044a825a47102095706ed82f6c2fb61fdb041d832341d360d9b0bcd87e6c18b60bbb061382aec18f608c706dd8329ca0e60f2d1c998351412b2094b073982fcc1c56081b3f6182cc43f86082304a883c444b5e0c4306418243c1a720b39046c83cf4a14a09b904ee87e644279507386c48351412b230d105258392c12960d4b0fd9831cc1ce609730785823cc17e60e2b040d82c2cfd860b3112d79b6ce1052491ca6d9c5e0c167175b3be96824daab670c313f58596ce1b121fb1043896ae414ad69b38fff990cc106e0c8d3112825bcb8660d453b5983cb4e48976b3a89982054122a0c9515278349c164e0e9b06cd82eec18f6546d3a595f2ce923a0b8904149a474df8974b38fff8e4bc663e258d258a832bc9a6608230fe18320c1886692505258392c12960d4b05a587ecc18e60e7304b982dcc13160f2b04f582cac1c560b0b06d59055414865394a699c5fac3fd6081b0fd9831cc1ce61f8b04b582e2c12963676a899df8cc3fca0e1530f15f8ce3ffe392f198f89634962a0caf069882cc418f254e30bcd85fec1e4e09a70bd39b04c1bca4c92ae19c7ffc108a0f45044f92c5499c96433870987ffc18626d2907969fb4c108a0d15058a83c5417ca0c15046283d1417de089f315497e1414960e4b04a587ecc18e60e7307a582b2c1c56098d04b785d642fa24f85065787e44136208db066d83a6c1b360d2706d383a9cc5c57ed386a287ffc8b260b0d36c994b2410025753040a82454549e0d27059383c9c114e0ca7232883a6c1b36179b0fcd8316c18f60a870fc38209c17360dbb041d9ce4c3f220b910bc887d64138217c90bf69888aaea70e133ad685f44e0a6655306ed820ec1d360c5b046d8309c154e0ca7196f826c43f226a5332785954e3ffe69530fc89c94c195d695384d88236c19b60adb074d8366c2f36087b05a38349c1e0e0ea707138b74cf9c60e133529c379416ca4de2b929c20041722179104e085f2412120d650bf687ea41c760b3b074d87e6c11b60e7b2c048f242e0a71fff054d8266c17360e9b06cd85e6c11b60c7b0bed8d77413621f910bc8832bc52265808b9c9c200411b60c3b04d882f4413a24a12b6c9c384c152a1fe5070a82254bfc545938fff9ca4c152a1fe5070a9c64e112a61b120c48376c17b617db214183a6c1b36179b061382a9c18f60ba704639178c12dd7293b5899304ceb5a1fff34169724e195e1f912a495324e1c265b13074a5524e1c26098d0be8826c411b60cdb076d83a6c1b361f9b06ed838ec1976087b06938369c1d4e1ffb283883794b6270b652dce5ac4e3ffe0815048a83254549e47f1069382c9c1e4e08a7065383a6c1b36179b0fcd8316c18760bbb063d82e6c1b76083b2309832bc3eb2572904b787f0cf426259ea309c7e44a4257a13840083b441ba24a1384e096d8c2f91521384c6826c417a228bd170185f22d82742e314ce5304e3ffe0e793416832bac8270a950ff283854162a0895070987ffc8d060dbf30f1820dcbfc761b120c48376c17b617db074d8366c2f360c270553831ec104e0ba704638b74c8bc67bc13af19378eabc60f52baf1c2fb464ad55e384d18fc0cc78545e3858e8384c2fa242e32cb683d4c7e0609dcb0f1c3234eb5a0e130fff8e4bc962a331f12c6832bcfd860b312a7185e6c1e4e09a70bd398b8eb73a42e385b194d8af9c70b1d2cb6827741daa093d047a5538e3ffe0e2716e994294d94a089f05f78b50c6f260e4b3bf4831cc52ca08f3248e53d8e651224c2bbb1c20041b620bb105e8827444e615b6386f88f60ad6c70f0b12a18322ae6c747c305c054d8e17da4e6cb1b1c2b8cdac62a4f0fdc9658adac70d27079383a6c2f360c0705cd8231cc241596386a287ffced4608c507a282fbc113e5fa317899c98c9cc75f8516d85d98e11e2177105c083324153217a51836823e413c972638fff8d97cc5524bb107258252c1a960c730739825cc17960e2b0585829ac155a0af107848282418120b8127918aa02bf472629057e825ac1ad60b6b0fb587ecc18e60e7305b98382c14960a2b0fe58322c11360d7316d89c68c1e120a0906048ac0c550259a3862c9a68e184a0b0504f25c68e1b1208f10bb882e0419920a9912ba833e418b176a397a785e6c1e4e228f3d51c301c120e0e9b0fcd82d1c124e4702b151c301c120e0e9b0fcd82d1c124e3932ba51c2eccc94554a384e18fcbac9474d2323919228c4986456d05a35228e573e76b107035428e16160f0905048302417020cc92791c7fa4184a09e5048283be28e470a9b042d83a6c18b60c0705638930c12ea0cd5150f5f48e12ea0e75046a8e60a9a470b1517a785e6c1c8e268aa291c2c741c261fff058183c0c12a60d53077f9688c71020bdb06cd82a1c146a31b0ab11c2234c449662384469deb28c470c1d054a82072b4470f550476828d4183a374f053a5888e1002096105b0822e4d1596c2387058aef41a15742384008384416221f8107209008c1eaa0b7507838366c140e228ea011c3d5416ea0f0706cd8356c13c177c387aa82dd2af87)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2188b75dc2004163a09c1286d82c842f463831063a56aee10021fff044f97e1488962f133ad6920ec17de633b040a82454549e0d27059383c9c1d360d9b0bcd8256c2ef60c07063d835ec118e1779126191cec13c2673b85b09acea8e7708010490834843ff16b3b840082c742ec2096115b758cee163a653b079385e6c118e33fd2dbc85e8c7c25653bac9d85e6c118e655aac9dc384c3ffe518b0bed826ec14f617fb04d39b0ec174a0de505b2835941ea617c906d187f2469c23ad9065782a641d323c1923308324445896c3b870983a54114a0f25065285f243eb20f5304188c4f29077518b1b2f98aa414960e4b04a58352c3f660c730739825cc1e9608f3056582fcc1616175927c29696c1e120c09050493d6abbb70a9b05cd8216c1d36179b062d8309c1e4e0ac7152791c0a93b71fff07a28227c5e267adaa0edc3d14118a7d24af6dc7ffca31669b306df5db6e168e0d2712619ea8c18e97adb8fff9462c118a726305f75cb6e2fca0a15068a90b6e14f20e792d585736ed44277630bf2828541a2a0e7931885136e163a0e27177e8b62c102548db8ffe831d2e1b77f5b06995436e12b6177b30dc82782feb71fff0461825badeb70a6504b753d6ea31617b30505825acdf8a0b8105f9839ccd1794b5b8fd99656ae6b70d8d2aad54d6e162a38812dbc8cff4107634d11c195356e4bea464b25bc5556eff9a5c5ab2adc2314b6f2682b19fe5656e1ce60bf337e25256e1b12518b07058292c14560f0931548302414120afd15818ad5418b269a306645696e1b12518b0bb8823c4e6c60cc8b12dc5fdc1d9e0b3f2e2dd420cc8d96c5b858a98a0a98b70e9b06239188aa8b70a2b071587ecc1ce617b31fa95a16e1b12518b06fc85dc411e20cc91f408222c18e61fcb24525de6e14260ae32c4d85e743f3a0a2307118248c2f2e080f364d838dcbd36764b0fdf5b66eb6f238c319fe5d66e163a0e13054d8216c60060e9b062d8238c2ec60c2705638277472060f52af4dc3ad4191a518b3361928941a8a176f074689b042f360e2728528b74c1d3e2cad2961826bab937518b3b2e5b26e68ee0c4d2094892642f36084738258d1fab137751b2c8d826541b2a0b950ff3829dc109e0d9f049f824041e020a9d06ce87ee4c63609d71a3b831343f5e52612a1458c6e186268ab28c58377c5b260bfd11875d46ea3160d6904c787e3cec96418aac8dc7ee4d2370801058e9632ccc3617950fca831541d1a26c10bcd82e1c108e4e8ab30dc2004163a4d6b067482ba41dd20967059b83b3c18820d4104ae87d741d1a541aba0dc2ff4a5f1541b936085e6c16b609db047d8381c1b8e0e273bf58384c1586080304098304c4c7a2cd2bbf5d462c1a8a43eb16d88226c1ce60b6b131497e141e1e41a9074750faea3164f6b06189988c13c265eb047e8d80acbd72faf122f83474148e0d9b051d83624a3160f0f36b585f243f9262eb20d483a3c5e26444b3bb58332418120f0906b89fe14b08a0c8eb175c25ac1ad61f6b0fd9831cc16e61f7304f98382c14960af306b9825641ab273190784835c410427f853f41837a4191d4f6ba5b58355aeed70e0b058587ecc12e617b3159f56dae2ec609650bc252dae1e1e17d13f54829941aca0d0918df83472dad70d6512de535aebf966aab058689b042f360b9b05ad83bec1c0e08c707139e1acdcd60e171a3b87e9adcd748ab05bb82efc17ae0d452a359462c13862db1058d8226c3f660e730525829cc16d60c6f26ba85f44d951546ba4c5898f4c056718abc35c30c4111a6a4b070b82ddc177e0d1d062383a6c1a4e0d451387980ac944a73cd23d5c3624a3160ce505728270c5b6223a5058d83c6c11361fb30639839cc3ee60e0b052582bcc14e60b6b04ac835648d567319078482084170217a104cc828c410ba08290bf49fa0a8d570d893d55c7ec410e20f08b555dc0acec964e2ab955d462c1a8a258d0784834c41c161fb30679825ac4c525e8b0668512ae141229dcbc55c5e6c118e40aab455c7e34ac9548ab9e8489b044986179b2055c389cb6f2524b19fe5bcae1b12518b12c682cc41a6220af13578b6c4ca56262904b582dac3f660e730fb98382c1916491d1f80820a4771d652b86c49462c663e4b152d128292c1c960d4b0fd9831cc12e608f305859f2ca9c57518b070b82ddc177e0bd706a289634415e26af16d883a341a3a26c112918311c2f360e9b05ad8389c1a4e270f3fe5900b49449682b858e947a41c25702b9a3b9a62c9e51602b84638389cff9708fd1c9957f2e1d6a52cb2d659cf2c1d2e0df705fe83a344d82179b07139cb0ae79753c306c49462cd3961fb10438838041602084905fe83514c45a2db1139183c22d3970bfd251283a344d82179b07138b74cb2962f7d28c583514f99a0f330459946b2f5974acb06ac56b2e411e178d3cf052b2ea9aa7dc2b965d7984d5c152cb8586832344d82179b05cd82d6c170e084707139e32c5efa6c4cbc65dc12c4e1d58cb86c48284c158a0ec504e28379c3f6e0b8f05cf82d7c1e26764b04a68384ce7864a2506a283a344d82179b07138b74cb2960a1f3f21833bc3f464f83319682d8c1ea63253197b5652e163a282b06718ec0c1cfa09a30fd18ba7475a2096519295392e3f1a3732bb25c3634ac9726c112fa9192e2f3608c707139a92eb6f233fd12619492e163a39330fb18349c13ba0e9b055e8311c18ea0c2d048e5112e14560e2b0fd9839cc2f6672a8b825ce3841a3a0c47052383a6c1b360ddb075d8321c3f8e17bb078385f1cb71708012930823b411b2758b04e0838841a42558b04d890f845401758ba74182002ab170801058e8248416425d6112485a62e189a498ba930831bae3175e2d25125462e3eee0e4f2dc15062ec5160c4ebf45d78b4d7515e8b87058f25cd8454e8b870988cdc1a3a0ecd06238268c53615a8b843c95eb4c4494a8b8be896c2ae51708891fe4996cac5171fff06b482da42ed21f6907338359c1a6e0f3706c787e3c129e0f4f066782b3c1b9e0bcf05d982ff4de15) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x603906ab59d5e17fa0c6d05275ed5e1b12518b252b898a415fa096b06b582dac3ed61fb30639839cc16e60e0b05258372c3f960c8b06b99d06cab2e084507a2823141d1e0c8f38d183c2418120a0906648ac0c184a0c59068283be294af0e8d212b5c95ea316095918899eb2a84af518b2acb821141a2a0b15078a82f94182a0f45046283a3c191e4817273183c3c5f5e0cb9062193e5cca2e0d56a7cbd462cc5525f8522258292c1c96094b0fd9831cc1ce60f4b05658206c2eb20dc327c28320c53f60d0eaacbc2ecc15c6719705dc821e4b136096906ab5c65eed2e0a4f06a293a5c1aae09691d4c9506a9d2f0c8d37955da5ec8da179b05ad823ec1df60e0707139625c3fca08951c408376c17b60e9b06cd8311c18f60f0f045c832e4101a4622ac4bd506c2fca0a15204b83c3c14f209e0a04bc33d41a3a0c47052383a6c1b360d27075383514fed20f0f053c8355cd02e47ab3c8b8d80c11fa09e30bc283a3c902e7c47328bd7e148896483abc8bc384c18260805047e8323c104a0de912179ad8ca8b60d59241d8292c1c960e8f0fd9831ccb6d60f4b056583d4c5bba3b3cb10bc3ad4191a5c9abe0bc3474188e0a47074d8366c1bb60c870fe3828ec2f8e7890b40bc3514de55481786458ed4c5e255017842282c541e8a08c5050f833bc83ce09fd057e898a412d60d6b05b587dac3f660c73073982dcc13e60e0b06e5831ac3f960c8b06b99e79cf1060ad6bcf3daa0c3ffe518b05568b7f415e248a51e415079e3ffe4a2531548d97c1c960d4b0639825cc17960b0b053582ab415e20f09225583be2c5cf08ad3f2150b9e7102589abe73c20043ffe616707088244416220dc9054b87e041c820bb306c691d9c49860b47074d8256c11b609e104b4990c4136157678bcd83a1ccf85476787099e59c168e0f47046383a6c1b36179b061382a1c1e4e081306098b53c13460f53071982432f2cf77c305838221c1d36179b06939a19ac2cf0e130fff9d19c176609b3055983d3c1abe0a3f07a98349c1e4e0e9b0bcd8301c173608c715bb8930c106e6f2b05868aa3ae8cf6fa706c6823b48c3a24c3262d82d1ad0cf33fd1c1996de2e0cf0d8d19878817c2f3608c729ad57e9e161a5c5ab7d3c7ffca3160f4f06af828fca34e0ce505728b6c4474a0b1b044d87ecc1ce60a4b053982dac3ffe518b2eed898a456ee0d5904ac820dcfd0a71a7ab1191eaaa34f1fff2eed8addc106e0a8d235385f943fca560725639f49a8d4f65272b939b29c180e0907074d87e6c168e0d2704938930cfc516ca7a913821d43f6a1ffd3b6d83a6c160e0bc706138338c10021fff3d4387f8c13820e2104b7831e479c208f4ab93c7ffc113e4ac73e9397e1488962f133ad6831e490767c4706575f49e100208fd243d827042ec20f55063a5949e151a1fff31139449c56ee083720939bcaaa24f0b9b13389d66a824f5a27047e9489c180e0907074d87e6c168e0d2704939f8a2b44f518b3c829581c1c2a7f86a913c338c9a0d62278fff8227cbbb62b77041b87ffca31641c7047e898a4bf46096b06b582dac2ed61f6b05f787ecc18e60e7304b982dcc13e60af30fe58322c13960d7304bc9971c12de5dc705318cff485927f46aee3d462c914a0b813fec9571e18123a82b2e3c301c120e0e9b0fcd82d1c1a4e092704099a0ac182541c78fff97e1488962f133ad696aec1c2a483b05f79f11c195e52c72563c301c49a27aa2a963d931c9e8e0b2707938366c2f360c7b04638930cf0f564c799fe85e6c14f67f47043a87ed4edb60e9b061387e8c3fc57f4784099e1ec45fa0c26a7a3c2004e68e09c10590921ec3f6a09e33b6d83a6ca1b5734784008384c2ec20b6104b09091c8c8e087512618278cedb60f47066383a6c1b361f9b0bbd82a9c18f60b7b3e83826e42ef208c3040283d4c147217d2a323c2c741c261f6305b1827741ea60b4706d18fb8a848f08d5246d5f11ea3166847060082fa419220d5911628292c129617a525ad5a11ea31633451e0c87d942f4a1fa5184c5fe1e3ffe0a0534839ea8ceef6179b04dd87eec14f609a70bd39d6b4e50e0bef3b43832bc104a0de906ac8292c1c961fb3063983d2c1d960acb05e58386c2eb22e5d1d9e8e55451560ef90741835341545768784009121c13820ce33d43d341ccd6224c329d682beae50f080107099821c890e09c105b082584137208c307a98368c69c1448784008384c1c420d21059c87e0c85c60f52b043c20041c261f593e8382704164273073c3d9341c168e1763074d83d4c1b4650dab983c7ed4edb60e9b0fd19436afa0f080105b08258411714d0784008204c184e0e9b067d99ac490f609c0b483c349c164e0f27074d8366c2f360c07063d8231c4986787b3ad65581e3ffe5abb0502941ec17de545b237d82054122a2a4f04d98349c164e0f27074d8366c2f360bbb060383b1c15f60d7b046382de4498675ad3afd832bc104a0de906ac8292c1c961fb3063983d2c1d960acb05e58386c2eb22e5d1d9e8e5541df209f9074197c2aebf70801058e987ecf94266b10bcc8270413ba0e210690936cac3f7080107718862411aa1783063a83af42ec20b1904e051bee95f60f270bcd8338c67f94afb870987ffcf546777b0bcd85f6c13761fbb0bfd97dec174a0de50532825941cca09e5046c83d4c2f920825065787e0c7dd95f7b8fff83a54aef6096ebbbdc231cdb35577b84008384c3eb617db069d826ec14f609fb0bfd8221c2f4e417b0552826941a521f5907a985d8c80d208c305b083ae41a6609c10bfa82c8416e9417b84008384c2f920831293d821d449860f4706cd82aeca0e20da505e99ee0c11e9527b87099e1ec168e0f47074d8366c184e0abb0609941c41ba60da4bc3dc200490f6673b04e0521ee10020b211947541ee1c2663bb14f785e6c2fb60f270bd39ceec1bca08a5065285f241ea617630ff69c36ae7771fff37ad90c92c7770801040a82454549e09b3069382c9c1e4e0e9b06cd85e6c180e0afb04638930cdd7617613358831d411aa) (ReplayFast.packedGroup 6 0x6ad6b977c3514a5df49db2aa758bbe1e5a554ea177c278412b6175b074d8296c2f0e0b4706839fc0a89df0f2d25e75e3bea3160d4516db9c19a91df518b075a98a2aa1df0b1d070987ffc1a460b230791837fcdf5a087eabb7d46bc8e9d676f8fff919bc1d6a6e6f21b785ec413ee55b32f378395a86df0d890fff9462c8ade1fb1043883bdcab66728aa2b7c7ffcd5ae416f077f837fc1abe0e3f053f97b6a82df5a2f2a56979be191a7bceb737c7ffc11020c67064b87e5ca85d466f8fff991bc18ce096705f38205c162e0c9704cb87e5c1c2e64ad05d9831b4bf4d546fad4187e9ac8df1fff36d79ab5cbd5e506f04fb92f3cda41506f8fff9bebc1c7e0f3f055f946badf5f0b1d070987ffcc75e0b03078183bfc17664bcf25d7c28dc12d20a4d2b9058ebe1c265daf05299eababb5f61af3d575b6be3ffe17b1059b821dc1cee08f7077b82fdc181e0b7738d7c31b4e6b551af8636936dac35f1fff23a7829fafd5f4db7228757abe3ffe0dbf05ef85efc137e1777043f9d0baf55f518b25e7954843ffe0ae32a5787e7c1abe09df076b968bcda520c6d28a7552be3ffe48af06ff824dcb65e6d292c97522be3ffe772f3717918bcda520e3f2f6d821b4a316452ebb97c7ffcb65e0e3f041b92cbcbdb55b2f84b49b4bad65f0b9736e752cbeda5261b10bed85e6c17362b7705d69953ada5f0e57049b8375cb45e0eb523a7514bebc9e4bb13e73564be163a0e13231783b7416460f23043f831b49a425e4eb717c7ffc106e0e57049b828dc8c5f4a253d17c31b4b45f542f05ef85efc18be09bf05278385ce85e087905eb825a49785742f87569d83aa85f0ae32ad995f3cd79e5cad06ab87e9cf95a1fd7074683ab4944a1fb928c59bcdc1a8a6412abe7c21e4191a64ad3de7d462ccb8a63acb5e7daf0c17bd4bcfa8c583514f20a6f2ab1e7c3624a3161fb104389ca2adb9f08010fff83d0411821fe10708824441b920a670bf382a5c1b2e0857062b87e041c820dad0fdc9233c161a7ccf075a8323410ce0bb304b489b042f360b5b1c709f082f99f09173a679c13ad99f5bb7139b9d98ae99f64cf04b49d08ac99f58cf04339bc84d19d58cf86189fea2d19f574f06735233e176640cf04b49a05c10cd40cf86a29bcac19ce0867053c831347d4d574f853c8fa9ace9f0b6b392b51d3e18da450ebda7d6edc1ae20bccb5a7c2994c64a0cb6b9a7c31b49a9e0bc905cb8315cbc9e3a773e735353ea29e494f305b5553ef9ce5e4eb2a7c7ffc1dfe0dff053f9f13c1b7d494f85bf833fc8a1d514f8fff8357c11be09df29475793e163a0e130fff9f13c16460f2307298315c1c1e0dff06c69688c152a492d102f5093e925a7facbe27c7ffc151a644f0bf3831dce946095eb227c7ffce09e0857050783b7ce6b609feb827c7ffcbf1e0d970bfb9d28c15fd5f8f840087ffc871e0911058882a5cd71e0b15078a95f0ad71f538f054a95d9c5e9d538f85d98fe9ac71f249f058e50e3e3ffe7c8f2ac783bdc13ee0f4f26475563e100274a30738825c41d924e8f058a89b049ec60b1d136085e6c1c0e08c73e9153a3e17662f4f0bcd83c9caa1e0a3512618fcdc1e8e0d9b0fc354a3e10ee0d8f0bcf9143af91f1fff06339d28c192d4c8f86af828fcea1d548f85268219c891f095704eb87e9c14ae0e37061b9143aa11f518b067282b941dca2db111d282c6c1e36089b064d87ecc18e60e7305b987dcc1c160af3053982a2cc66d7d0f8fff821143f726f2b12c15d43ea3166362aa87c28d4c5460e74a287c384cec1e0b6d04df87e34816e0c47072383a6c2f36178705a38381cfe05760fa2fb8317c87ee0b0d3a5182b8c17660d4506c49462cf7ee7ce7058a83d14118a0e1f05779205cefee2629057e825ac1ad61f6b0fd9831cc16e60e0b0525828ac3f960d73233b5dfdebf0a444b2090920ec1dad7bf7a8c5832cc5b6209c330b397e141e8a0e1ea1fbc2ecc1a8a6f2b076b825a4149a74a327588adda8bef60b707469462caab60d4535bb830c4d5ee0a95058a8e204be6e083b0bcd8316c118e0e2706539ff2cc8256af7a8c589b042f360b5b04638389c4e1e718b131482ecc12d60d6b05b587dac1a3a1fb30639839cc16e60c47052587f2c19160d73074d8349cff960f4504628347c1dde71a324ad5adde1b12518b05eb825a4a4ee0dfd131482bf41766096b06b582dac3ed61fb30639839cc16e60e0b0525828ac3f960c8b06b99ea84b2360f4504628347c1dde4677b8d19e9de1e120c09050483324560659a2a93bd2894f5420d8928c582b8c1766591b07a2823141a3e0eef240b9112cc552365f052596edc3f6617710584823c42f960cc905c085e94153209e5047c83c12b76f0d8928c59112cc552365f07258352c18e6097305e59428a9b6f0801058e87ffc2f2a1f95042a831543f3e0c3f071f8290416820bdf345b8375c6ea6096933d6904a42f360e070423831d415c60bb32d1083474188e0a47074d8366c1bb60f070be482dd415da0cb105168378c85cd68b7861883a34d7d263e92f9b582de19666f36a05bc384c1ada4622af9bc2a5440bd6f37a8c582ccc1dca2db1058d8226c3f660e730525832ac14e60b6b219b58cdeddae6bd6a19bc2c741c266637068182c0c11062629229b594deae4217bea29bcc44c5f060d5904ac82dbc153e1fef04f483264ed060a650757831e41e4a38c1049c598de163a0e132a1b82c8c1146262918898be0c12b21f6f04cf8a72c19327ca112eb89af2a86f26293eeb8c44c5f060d5904ac8a72ced067bd733eb8dfa417ae0dd7066b8235c85ce3a1d14f759f5ea31671a72ed65ef5e12d22be92c4d5af5e1b12518b31128fcbc1662651d06985f75ee4ae2f8318898356412b20b0d06468a72ced0637e92c4d87f9412d2205f06eb8335c2f360ce3226d5bb5e1b12518b2a5182cc41a62491d04148fc04531d6ad7840082c743ffe08e9067482ba41dd20b67045b85e3c169e08cf04e787f3c18820d4104ae87d74f6ae0f2d33ab83514a3160c6d0527956ccaa42)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x518b42208275c12d20d4522ef8b6c416361fb30655826d4161a469ec220c3234a31609b5065582aac1d560dab0fd9831cc1ce60b73067983c2c3f160b1b047982e2c17960bf307158206c16962db1069882cc410460d8928c5835144b5e0e9105c48bfdc19a1fb81840087ffca316bc017e00a0604158217b10538839c412e20ec904e48319c1e6e09f70ffb8383c10820941072ba46042eee0c8d2d4583a341d6e0bb32847961b41e5a08ed23118311c148e0e9b06cd85e1c1b4e0d871cf094534519e0dccc8c0c3ad43f1a0c6d21779793b03031fff7d4082da42ed21f690733834dc1b1e1f8f04a783d3c159e0bcf24778313c18da0bb33c777ea06163a0e130fffbd20411ba0d03058183c0c12a60d5304cb82fdc1dfe0a377e40a18042f7dfc81875a9e1b417669c81ab908e2041bb60e9b058389f73e9031fff7040837fc192e0ef706af838fc14fe08372277a22041d6a0ae3397783b94cfad88818fff9462c1b7e5edb0646976b3c1038f01058b823dc187e0cff0febb3c041e5a5a2f075a986bb9e038601228763c061b1293010fd8821c412920877073b8303c16020849052b82ecd16020f2d063698f3c16ed8b01e98082ddc3f1a5c5ae980c3234e5559301858e8384de402fa013cf783ad415c60bb372808348c16460e53049b832341d1a706d04229bcabca03518b2d17a44041dca2db1379b82c6c11360ed70fd9839cc191a0a4b0655829ccce9d9101d080a18041dada101e3008375c1d1a646d0bcd82d6c170e0e2706a2ad804162a270f39e66d8065ba6270f2f168e204d53a0f56e300c3234d02d860187469885bf4030be7040b87e5cc95a1fa7058683234aab60e16f900c3cb524021f973d1764806e0fe0eb522b79b4bc191a508efe00c30c53801bc0185e48359cd65d9c01840087ffca31677bf0599832cc1dca2db1058d8226c3f660e7307058292c19560a7305b59d7fc158217b1063383cdc13ee1ff70707825a4bffe0f2d06369b4a4bd5d5fffa9ff85ddc5f065f8504ac835641b6e29cb0bdb83adced060a7935a754ffee4ae095906ac83adc161a7683053c978c2ebff518b28bf83ad4c5166d29079696dfc12d26eff07098254c1aa6099705fb9bcdaddff5aff05f38205c162e1f97325682c34873d5aff870990bfcd9fe0a5307298303cde6d42ff873b87e7c187e4336b67fc3624f5560e133bbf90cdc1ada0b6d050e8311c148e0e47074d8366c2f36178705a38361c83b64c3ebbbfcc9dc12b20d593b418afa44c6d5b7f8fff83bfc1bfe0c97077b8357c1c7e0a7f2abf87f941c2a0b1538c9555fe83b61fff04ac83564e4ae768304b7984b4b925517f8fff9a9fc1dfe0dff064b83bdc1e9e0e3f053f836fcb4fe0f2d2ed7569fe83b6554eb53fcd78ca8fe0be7040b82c5c132e1f9714288385c18da546f2f27551fe163a687f066e82fdce69e17beb43fd01fca0fe707f8bd697abaa0ff4d4f055f9faba80ff0877073b823dc181e45ef05bb5defed77e17b1047b82fdc15c60d4522ef5aefe10021fff205f82b0414e20e7104b883b2413920c67079b827dc3fee0e0f04208250412d262bf075a956cc1e5a0bb32b6182c744d8238e10bcd82d6c170e084704638389c8d860d1506f092a2c1d6d62bf86c49462c2eee0a4d06369c2fc108a0f45046285edc1b6e365f2c1c9112cd99d70bf85d98b9dc59be0b46a05fc384c3ffe673f04a983bfc1a8a178d2def59cfe1c261fff341f835b416da0b1704a7830fc14fe0cff04b4960fc1d6a55b3079682ecc143a0c4705238391c1d360d9b0bcd85e1c168e0d8705ad930fc10020845068a83d14118a0f1f06f78d97cb0725bb706b8823c4139a0b811a5b82c841b420de0a61fc2c745ba6678304ee82e8c167a0eccac1fd86bc137d683fb81f83514b7bd703f8fff82c34c95a57df0746837fc1abe0e3f042697b6aafbf1fff07a7923bc149a0c4eadefd4f7c1a6e0d8f05679777aa7bf6ddf073b87e7c1e7e5ddf85719f57adbbf511f0fff82b8c8bbe696d077f5177ebfde611f38ef835a412ce4aeeb8efc384c3ffe7d5f05e285f1417ce0d8f0bcf87e7c1abe09df33b7825a4aa3e0bb307968200465ba08ed06238291c1c8e0947074d8366c2f361f9b054d821ec190e17870fe383c1c2f8e0e27076d90d7c8ebe62233f9083884136217d10bd751d7e1a2a0a79073c832c4eb166911047a82754fe41435fb51085ebafabf1fff24af837fc192e0f4f051f838fcbdb6676f075a83cb4a5dd495f84b49397c132a1f8f055f99dbc17660f2d34585397e163a0e132dcf8348c16460f230fcb82f3c117e676f05d983cb4eb66485f04008cb74726e0a47065a8366cfe420d87049082c841799485f95bb82a6c1d360987061389af42fc60f450462821d4133e0c1f1b2f960e4f69d5b9faf4f832041502676f05d983cb4873f4129124c8e3844a460d1d1bb0897bc2f360c47052382e1c1c4e0e9b06cd87f1c147617c7338f9736abd3f489f05d983ab4cd3e59ef06ef59a7e1d6a469fa0948926471c20d1d1bb0897bc2f360c4705238211c1c4e0e9b06cd83aec3f8e0a3b0bdd83c1c2f8e7fef2e6d5227ea316551f20c583ab41766718b20948e3844a46179b05c399c7e1a3a376106238291c1d360d9b0693828ec1e0e17c7368f83454e5956d1fb30d85f94142a42daaa8fd462c1d6a711f05b485da43ed22db72d775c47efd5e511f879699dbac23f0d890fff83a0413020949059b821dc1cee0ef7060799dbc12d20bb30796904a4493238e1129185e6c8c4208473f4583474188e0a47074d8366c1bb60ebb064387f1c2f760f070be39ffbee5b65b8aaff7c7ffc161a64ad33f785e341ded67efbdf7835a495dd7bef8fff92fbc2f1a0d5ea5f7c5e343ffe0dff07a7828fc1c7e5edb33b783ad4fa1e62eeaaf7d1d3c137d65efaa47967ba8bdf0a4d2cf75e7bea1de7eaeacf7c26b4b5065e4ea4f7c7ffca31608c507a282fbcbf46089eaf77c278412b608ed051a83a6c2f0e0e2ca377c5e7c8e9d7aef87a296bbe1d6a0c6d2aa752bbe109e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xdaa1077faea861766caa0ed50c7ffc15c6caa105d9a7c8395430ae3795062a861d9e6ad6f950c20043ffe93210586b128415820e7104b883b24139209f70bfb87fdc1c1e084104a0bee0411fa0bfd0bbb9793dec425eeee250c284c3ffee7214510b828414060e0306cbb22863ebe0b3f05ff822741d3abb41057f782861002fb815f908230418aeaa20df90c7ffd5e429f2186ff838fdf441af21858e8384da0420d2305918394ce0d99721a127821fbce430b1d070987ffc18060d03058183c0c12a60d5305cb83bfdf7020bfd4e4085efba6435621229164c86163a0e130fffbd48418060b03078183bfdf702cd2105fe85efb9a430d45379592ebbea430b1d4510b44841dba0c57070782ffc4d7afb81061383a6c1536e221049bac4841d6a2b772f276c48617fa087ee890c20043ffe9621056083b2413ee17f77dc0823f417fa177771108395c149af62184b4897d4f15656b0cb10c7ffdd4420aff071fbee05f4430bfd0fff836fc1a8a554ef510db73da041aa2185fe8351510418a218fff8225c15ee0a7f067fb4083c4431fff6e108285c1aee0e3f055fa5303b843ec2105ff9a05bd843f8217720b308614261fff05018380c1b2e17f70faf822741d3acb41057f7e0863ffeb02106a2a20851e820aff2aa7836fb10430d972aa78245b604317f7340b74087df820b17047b8253c3fbe0c3f06bf823fdf7020bfd2af77bf07a7820d8105b485da43ed20e67069b87e3c199e0dcf24778313df702518b06fe83514b5de7aef046282a3c111e21b7062c74f06142694c10bce8288c1c4609230bcb8203c1dbe0cbf38d787efc176666c306a2b6b05a3820b0d0646838dc12d20ead124c991b471c2779b0bcd85f94142a0e79053c8389cf82dd1c1e66083cb55d823881362d83a34be6e176f0bcd82e1c1c4e6a9cd760d462c1d1a779b323685f942f360e2715c583a7c2ede30e9063c8b2b4135ddac187a2823141d3e081f246183564733e17b30439829cc3f660c7307398382c1b961fcb06459571cc54a0af9342d73306a3160dad2512825a4893a0e36ca60c36251e820a8104088304417ce0817074bbee0417fa0e176060831b44c52096b0fd9827cc1c6265ef0fd370306161a0c6d2fc7898a412d61fb304f9a49041462448ec7a0c284df2820b9d05018380c1bee1f5f059f822741d3abb41e5a082efc17660c6d06c69896b96830ae305d9a95041862096961a082c341d5a439ee1a0c2ff41a8a0bc3369485fac10360f2d0fd9839cc2f66094b04ac83564d64a2e69348d69506a3160c37064695573f2838941043b85e7c3f3efb8105fe91bbc18bd8941d72083ad53c82ee4104ca83654172a0901078082a741b3a0bfd4120679061302ee4185febee035c83a64104c0bee041a8a262904b587ecc1c1646aad320fe904132a576f05ef7e907148208fd75208377ce85dea4185d9831b43f1a7a82c520fee041bbe0ae30636b8903248309693994789061a8a5aef058a883bb04830ddf057182ecc1b5a) (ReplayFast.packedGroup 4 0xbb40d9b0c7ee5a0420c6d043f78d863ffe0c03069f85ffc1dfeb1a1063685efb3ac3c96146b0834fc2ffe8e60c6b0f5585eac3084f0be7a8683aac3a56104bb8283d1cc1a5618fffae58413fe0a3f47306e587d2c2085760b066586117ea160f4b0e85841846c160e4b0c7ffc3fc20c6704b38325c132ee1618fcba85863f72d020e0b0c7ffd1cc20c1704bb8213c3fbe0a3f069f822fd2f418e61e0d082114162a0f1550d0ad1842fee0d8928c587ee5f7020afd1314825ac1ad60b6b0fb583d14118a1fb30639839cc16e617b706db8382c14960a2b0fe58322c11360d7338d18b6c4f4edb461ca3082f24d65d9461858e8384c3ffefba168308300c16060f03077f828dc10f2fb81379582ff4161a6536e830f9e8580c28a21043c87f5b80c30b1d0709a5e8416460f23072982ffc126e08797dc09bcac17fa0b0d4b9065e863f728f40f3d0c7ffc15fe0837043caae83f7431fff48d0b2e8415fe1fb955d0d27bdf701cba1858ea0e8419ba0c030fdcbee0417fa17bf0526b4c8307439da16ed082afda341dda1f6d0b66833b4309df68d07b686163a0e13075a9793c56ee0a9b074d8309da3420d23059182ffca25a1fb97dc07668793420bbf043f87ee54c81c9a1d8d082ffc3f72cc20d8d0c7ee5dc81d1a18fdcbbf0323430b7f0fdca288343431fb94550706863f720a130fffa2a85ad42b6a106018280c1c060d970bfbb22836d4396a17dc075a8616fe8a20cb50c7ffd8d42baa104fb71a863ffe))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4ac3050f85de4fc860cef0fd19b2949ac2638f04027478697860f2d2c65823141e8a0cef31738287b7dc30eb50fdc82b8c18da0bb306a29ca0df9c24a257370836349ab5e6e187a282314143e0cef31548d97c1c960d4b0639825cc17960b0b51708282416120b810ff483be345c30f091836823c46245fce1847e898a412d61fb305158279413864e4b06c69405b69c39d610796a938412cef560d270fe38417920c1735977e3863ffee0e104bb827dc2fee0a0f063685ddc17fafb812ad9821e41cade0e1c8d087ffdbec20e3f079f82afd42c1df618fffb8d851ec20c2350b0827fb1ec31fff53b082bfc147eb1a105d6836fb4ec3996170b0a768566c2b1a105098280c1c060bff044e83a743f72) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1fff700885ec41a920a67059b83bdc17ee0c0f50b0780461b120a130fffad384198a0ac50762827141bce17e7063b82e3c1b3e0b9f052f8257c16be175f066f82b7c2f120a49078982a4d7dc2085f057182ecc3f7273c306a2b47843fca0e15058a8225412d23881106882b5c1bb617db064693d141d36179b0796822b41e7609870613835ecbd86) (ReplayFast.packedGroup 0 0x1fff6c08835a41ace0f3704c783d3c159e0bcf50b0760461b12))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 110 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 110 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 110 ||| neg 124)) (b1 : f 1 = true) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b23 : f 23 = false) (b32 : f 32 = true) (b38 : f 38 = false) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b76 : f 76 = false) (b77 : f 77 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b110 : f 110 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 8, 25, 32, 41, 46, 65, 76, 86, 99, 113, 152, 155, 168, 193, 205, 207, 213, 215, 220, 249] := by
    by_contra hno
    have : (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 110 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 8 ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 41 ||| 2 ^ 46 ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 86 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 152 ||| 2 ^ 155 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 220 ||| 2 ^ 249).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h46 : (2 ^ 46 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h220 : (2 ^ 220 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h8, h25, h32, h41, h46, h65, h76, h86, h99, h113, h152, h155, h168, h193, h205, h207, h213, h215, h220, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 46/2=23 by decide, show 46%2=0 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek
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
  have b23 : CertH5.Sinz.extAssign p w 23 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, true, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact Packed33Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b1 b4 b12 b16 b20 b23 b32 b38 b43 b49 b56 b76 b77 b84 b96 b102 b103 b106 b107 b110 b124


namespace Packed33Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed33Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1960ffe83ff40ff837fb0e96069682ff40a58125b804b078b407fa1dfc0e2d818b028b40458385bc1858085a082d00160fe6c1bf81f9a07cd0de605e6e03cc1dcd06e6817f027f605cc09cd00e600fef87b303b340d9a0acc02cd873303334099a08cc00cdc3e981e9a1efd077e03a6c3698169a034c1d4de0d4c054d04a68053079360e4c064d05260126e1c4c0c4d0226821301bf61b8c038d0ec606c6fc35f8151a1c8d0646057ec05f83e1a0f0d03860586e030c1d0d0686814302436010c1e0d0e7e0506f0e0606068103410183feb05fa067e813f00fd70efa06fa817d413e803eb0f7a077a81bd02bd7c05e839ea0cf5027a047ac01e83eea0f7503ba0dbae0b7403750eba835d015d6097401750f3a033af047e007e829d404e838eb063a023a821d001d70fda07da81ed43768176b01da0eda836d016d7f04da00da87ad41d683efb035a055a80ad40968016b87cd01cd4366a0b34033583df074d41a680a6bc1268026a1e35071a031ac1468046a1c35061a021ae083400350fea83f501f561bd40bd503be0dbef80f5077541baa05d409d5807507b541daa06d40ad5c05a839aa0cd5026a046ac01a81eaa07541b55e0b7c0b5501aa875501556095401550f2a032ae0a5402550e2a831501156085400550fca01befc3af81afa0f9503ca0dcac0af8172a03950eca06cae0594099500ca87a5025f6017c1e7d073e064af033e024a82254012814fb0f8a013e871f031f7038a0d8a82c5406283a2b068a028a824500457c3c2808fa087d070a030ac142800fa1fbd010a0e0ae0c140fbd03de81050205600141bbd05de0ff2f07f203f282f9407c83bcb06f202f28279007970f72077280ef43b781b7b02de057280b907397f826f0339409ca08e400e587d9006f41eca1ebc0765c36c816ca0365075e06b2c0ac812ca016406bde1e640abd0732819900af61cbc0a650132832f012f70e3206328119410c8117b005e003287e903e97c0f48374a0ba501d20ed2c3e781e7a073d0d9e06d2e05a409a500d282cf00cf61d3c0d3d029e0352f05520152824f43948027b025204528029078f70f92079281c943648164b0192071e818f028f7e1d240d2502928249008f61c3c0c3d021e820f004970f12001e838943fb80c4b051201128709030978209000941f8a07c40fdd86f102f1407883b8b837101714138a07dc1bdd807102f7407b83d8be0ec41ddd056280b1037761cc40cc502628231003170fa207a2817740e88368b05a201a28277075178077035143dba0edc05458251005143c881c8b819101b74148a0adc02458711011141088008bf87e103e140f0a0b840385836101614130a01841e85c1d080d0a0a85016e0e6ec0508390a0c840485e0cdc0885004287c103c1607041b0501820682e05040905008287810137608dc0e0503020502f808107014180a040408058001003741ff21bf803f9c3bf01bf205f904fc0faec03f03df20f5c075de1b5c0b5d077c81be00d761d5c0af9017c0e7ce04f808f906ae81570257600f81f7900ae07bcfc0ef036f20b7901bc0ebcc1af03cba0e5d04bc032ee01781e79073c829e009e61c780479052e043cf0fdc012e83ee40f70377305dc0e2e831701177042e002e87e741f380f3b0dce05ce80e707677c1b381e72059d04ce00cec0e7036721e9d074e034ee0a9c029d0e4e8327078e606380a39011c061cf021c041c800e43fb00fb30dec024e82f60776706ec02ec8276411383db3076c036c82b600b67fc39b019b204d9046c006cc3eb01eb207590dac05ace03581d5906ac8256005661e58009d0f8e078ef012c0e2c81c7418b008b30d8e042c8016416383f3380c703e640f320b9803998766036640b301333e1d1c0199068e814707a660e980699054c80a6024770e4c064c81264113001330f8c078c81c606c6782c60047406321d180d198246004643c383c3383860186404321c180819800603fa40fd01c3bf0df405f48187407d0143b0ef406f4817a4043813d3807a07ba41dd206e80ae980ba073a419d009d3c11d0383a1f6907b403b4c36d016d203681d69c1ad00ad20c1d020e040ec003812d21e680e69f03340534811a43f503fdb07d403d486ea41fd8175381fb00ea43b520da805a9826a006a437d81d53c17d80d520aa90e540654c0950115200a81f29c1e5007da0b290e940694c0a50125201281e29fc1c500c520a2901140ef6c38501852042904140014e1fc807c90de48772037260dec05c904e40f64f0764036482b243990199302f602648232003270fa404f683d240e90369305a401a48752007b7c1a900a92094900a40724c0c9014921c4906240f76e04480849002483e201e261b880eed06c402c4f00c40f4482a2405103913064402448222002270f84078481c243610161301840e84834201427e090801090f048382018260a0802090376870203027057602048202400103fe307f803f886fc02fc780fc077c41be205f009f1807c03bc40de015e380bc073c419e204f008f1803c07dc41ee00ee3e1b700b7101b880bb075c60d70057104b8805c079c70e760538833b409d804e304760e38831c003b7821c001c43eda1fb00f6d83ec01ec417603b63836c016c41362076c1b6d82db006c43d601d63fc0d60156202b101b60eb6c1ad839620cb1025802b6e096c016d005887cc03cc61e6c0e6d03360398f05980198874c41a600a6304980098878c41c600c63828c008c4186204300831800c07f441fa00fa3e1bd00bd10ee8829b009b605d009d100e887b403b470368056880b4419a009a30468006887d403d4781d406d4416a203501d51871b035440aa012a38054079441ca206500a51831b0094438a008dbf0228002883e440f20372305c801c8876441b200b238264006443d220e90086d81a402a44052000dbc39201922049104480048c3e201e2207101fadc1f580f5a1bad05880188c17583a2203ac0d11f02880488804443b581c2306d602d68184413581423806b0084438220c10041187ab0204400203fc3c1fc00fc21be105f001f0c3bc01bc209e001e1c3dc00dc20ae107560170c39c019c204e008e1fc01c03ec20f6103b00db0c0d58155a0b6101b00eb0e0d60056104b080ab005861e600e6103300530f01300e308318408c010c300300fd083e801e870dd005d080e843b401b4302d004d0806807a87c154005421ca106500450c01403e421cad07900390e0cac1b21059080c8074860d20052104900f10f071003108288404403843025606108108020870010045687f040f80378305e001e0877003707e05c001c10f6083b001b060ac002c10e608330013070460006087d0401580e8305a001a087500350781500250402821e400e418190029040480388387cb011043f020f80078186e002e041e580703e1d800d8102c08260006061e800e81054080a0072070640039681204110001030f80078081c006c0782c000c043a020d0005018040078041c000c0386cb0280404021c000b2d83000100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa089814cb024181120298fe482e227f9308930bf14bf2610e60d6b0504836c413620ac299e4c31544d9123c986dc826127b931fd316e4c7fcc10b135c9875185d8c14460beb05e9823aa43930aa31164827ac2f822f889364c2e3440121f471d808ca0245930aa3062e82bac17a60eaa9264c35b418aa3f810fd687f1c184e091b0f8d87b1c124e0d8705a682a74187a1f3496a4c7ffc137e1ff5059f4e5263ffe0c0d040687cfa42931fff072b8343411ad36499bf882d324c9309351d24cd48417052a498f8885c941791224986d9833ac44220aa29a24c7ffc10e2092d06128244a609309d310844812613a6086a9fc4c27ac5f130a3304b9828224f1333e105044ee263f820bc105048c68417a13d898bce836746b130aa312d082e0a73130e09075189984674209350fe48278411960ccb056585b2c13a60bd30fe9820cc2f16173305598292c14d60e730f7582f441b060b8305048328c16920a9304e0824443eb216e50562824142f49210985f987e627c130c1d0b9582aac13a60a330439830cc77e20c011ef84b0261ce6083304058216270130a31071882d44482120099ea082e345fe31f1b06634dfc63e360dc693f8c5c6c2d813bf185c087f04141133f1856182a8a47e309d305f94f7c6183a172b0f958274c17a6087304a5833ac11d60855065182a8c2e1a08091978c23c4144522f184e9821ca79e317b105d882b0a69e30aa30fce8216271e30e3105e485d6c16360a3a9fb8c5d8c76e20dea9bb8c7cb414d927719f6085d6a76e309d30465828d266e3174905c448dc63ee20b889eb8c5b042fb61f1b0b8d495c63d960a3306058216262e309d310b8c2fcc17313e7186ed834ec12920ead1d38c2d441d512a7184858342c17a61fd3066582d2c10aa0a349c38c7bac1066080b05cc481c61d461ed30be98274c3fa60ceb1d5885fac59c123b184e987b4a7b6331b10b6e8328c13d60a3304b983022636333e10604486c62ec61fc30bc94bac6105216e49b58c2e042ee20b889d58c21ac19d60e831158c5b7419453cb184e9837aa59630ea306a1826742f3a1f9d04618c4c468622c3105c082e84146a08cb056585b2c13a61fd30419837ac14d61eeb19184c4c61d461ed30be98274c3fa6086b067585fac64630e83065182a4c2ec52c3186008f74268630ea311b08274c1bd617630604829cc12e61fd30519829ac13d60e8305498328a7ba30ea312a88c34455a209d30465821ac19d60935051a83a0c19460af518284ab461c120b730ba582e24105216e5052587f4c159628109868c3a8c1d620a090439829cc13a61fd306f58292c14d617630b7282e4c1d0525518704899442e9208c905048308418e60bd30499499461d463991074182e0c15ea279104e98232c19d60a3506518c14615260cd50bb187d2c17a60bea93c8c3a8c2e9617ab048182a4c19aa0ca3051a889843dd539918435831ac14d609d305e987f4c1416090b06c5829cc14b20d2505048270415b13491870483a8c183a172b045582aac13a61fd30519821cc1096094b0465835ac19d61f73061982a8c18120a0917f082e24105217710b7282e0418260a790bd882b0a44231f430461821c258230aa31a08c2674183924118f8882522702308710ff84a046126a0a35057a833527fc33a410fa34bf861d620db105c08215417420a3499f0c3a8c10e60a7304b98274c3fa60a3306f5829ac13d63ce09f70c3a8c16e608f304e9828cc10d60ceb0ff58f3861d062ce1865182a8c3f8638e1840985d8a51c317870fc38246c16360ddb06b38209c65022c0105364cd861a86176291b0c21cc18113d618fe9822aa5ac30a730fe98292a4ac30d6d0bea835841a7a08f490b0c35b42eba28609730c7ef42f7a1ebe9330c7bd4181209351930c39cc44c308330b654f1861a720b39065c8396248c30c1d0fa182a8a50c31f5d04494c1861ada0b03047a85cf4167137a18b81823d4189a0d5295d0c37541c9933a18f7a8e6845542093496d0c307413a6172a92d0cb8842dd539a18f7a8374253430d0306a94c68665420a7290d0c328c4d4208589750c20cc101536a18f9189a86101608330f754aa86159632a18fe982aca454309d306754f2861346088315c04d2862ffa08929250c7fcc3f3138a1846d8326c144e096c9050c35b4187a083d06a94dc861bb62721848d87f1c12d92b2185548225446430a8704b683a6c1c4d3521853587f4c1595392186308a4861d5a0ea89890c216417063e218ff98b8863fa60a6a9b10cbb041ace08e7048d83a6c16b6083b1ca04b086155a17e29a10c268c16b608db048d8326c1bb60d670513825242fc609ad07364af061c6a33c18fcc87b2c14660c0a96e0c39942fc535c18400835b4132a0b9504b68e1041b693ec1858d87e1a5d830801050a8b0041a7e0d670bb38246c3e360b5b061d85c6c1c620c3105e48830610c20e210b604bd063e363d409ba0c7d6c2fb60c2706188252419520e6c9ea0c309c2ece2c0104b64950612360b7a9ca0cb80418612941870485b9410520bf09f20c382411920cc90489499063f8e3a41848d87b1a54830e7705bf8303478831f2d1fc04b1061c121ee104f082742708335810fc34a10611561fd30bf548106159a178e9fc0c7c545802086d13c0c359c7703091b0fe34ae062e261ffc99c0c307419aa3f010f954b60668020e089ac0c2c6c104d2581870d85b0273031f530bb14a6061c121fff04cf826fc17112e818f96821b26d030ead04a449a0617a20dc1042c4aa063e5a0e6c9940c36a42f5209489e40c304417a12c819600839b269030e09075182a241d1217629840c7d4c15fa0b829f80c2f4c3e952f0185fa825b26e031f95049a49c0617a60c6a9d80c246c1bb52b01860e82e0415563d018519830ca5a0309d306758328a4a030c2704b64e40612360e1a9480c35142f7a08589080c5f6c14622e0185a8825226c030949052885b0274031739046c4a8062f9a0e9f0bdf829fc5803300104d14d00617020b890be987f4c3ee53001866982b4c2fc5) (ReplayFast.packedGroup 6 0xb83121483362482b0e0906758fe2413a609b1197c4ff9613a60bd3042587e2c77cb17a50b724af9613a60cb306e848f963fe60b989ef2c28c41c62080104a88e4a273cb0a6506a8822545d8a0a309f72c3a8c120628189b72c5b94194609930bd24ab961c120b9905f987fcc13a61fd30f9982dcc15660c5105c4838443da12f6586a985f8a6ecb086b067582e0c10260aa299b2c2e6446cb0ea305f987fcc101609d30fe9820cc1bd60a6b0f758360c6ccb0b8305518328c152638e09932c5d8c44cb317106f54f1961d460a8b06f585c1470cb08230bb14a19670e20aa29832c7d6c2fb62fe89fd2c7c942fc52fa585e985fcc173127a58ba18b2946d4a0aa299d2c35b413460939071c87b941cca0a9914d2c5f8c7ed20a9c90d2c2f4c2fe53ea5855185de46d4b0aeb05e98322a754b08010518838c41ca20d5118744b2961c8a17430612835e2714b08010606828c41c620951068885b026e4b0ea307228209415460ca30b7285d0c132617629a92c5b7418392525867585bac3dd609d30fe9820cc5f892e258435829ac12d609d30fe9828cc3da60acb04d98ef12684b1763142083072704b0d5d054e4a0961d420dd09812c334411e920258fa883aa27f8b0cd107544bf163da60ab30b658ef1617022bc5871a826841ba123c58518824e44a820b5a9ae2c2c44176a277107184a7161cda0895071383a6c150d2ec586438326c11b526c58b8985f8a758b0d6d045a828f4156922c58f7582a8a798b0c170b5c8225a698b3fb90582493161c120ea306628357c11a616e49fa2c38243da60b7313a2cba6417013b4590bc87e62568b0cb30559826cc13a61fd3051985cac1bd61ff304b5890647c8b29d9042c8da641b063a458fcc82e74648b09dd060e489162dca3c4586d285d8a588b0e0905f985fcc13a60bd305b982a2c12162b8505c483844144a3a0095c2c7dc4134a0b0491c2c7ef418693d858f7a85d7a5b0b0b730fb98274c3fa60bf304558a76410b13e858f7e833625d0b0c5105a487b424d0b09c105f84ea16723209489542c5fac483132858749824a2450b0cb307598274c10660deb0725890642dc93085998283822410b0e090599832cc10961ed10b728232412213305846482d242dca2d6105f84d41612060afd07414e41610b20bf30bf98274c17a60a0b0b958242c14b20ad91d0085bf4144a0c1d058c887e2480b2179183c4e0163da617d306198274c3fa60a3305f9821ac2fd60aab042c890647bf30c1d05ce82e0a6bf3087105f8497e64d020b809cfcc5ba414223499042c487e61c121f9910dc82fcc3ee209d3197c4abe615720a4e997cc2dcc171122f997a085c6a79f31f99070483a8c17e617f304058274c17a608330f6982dcc14160deb0485839cc17020b89052c85d8c11e21efd05f882d242db12179868c82c6417021ed306198274c14660bf305558a7646e712c799c3c82cdc197217369c3cc2ae42d720eae983cccae453b227389fdcc2a2c1d1609d305e982fcc3e5629d90fcc48ee611e21f7105c08b60472721ed29cdcc39cc181129b98f698c6e613a6236090dcc7e6447e20b0b054587ae416093ab98b5b82ae412dd32b98f95832ac15560bd30419828cc1d161f0b06198b4e241730ab906274fce6182e2f39855c8325a6e733639042c49ce63f320bf304e987b4c16160a8b169cc2e043d7208f105824e4e613a60db115d44c4e61a7a0e98909cc38f41d313e398bd082e025c73201904054d8e63dd20c1c931cc35b418e20bc9061d828ec1c76093b048d82c6c3e360c9b0fdd82dec124e082706cd85fec188e1fa7072c8b5a44ad20a9d05818b8624bb33f690bf14e7662dfa0c1c94ecc5af47c3131d9851982aac18393ed98b7482e025db30b9d060e4db66112a170706438246c193624e9046d838c259b30e09172c8274c19660db304398232c10d639a105e8824d41c6a09a105e08b6043f9208510bf88302410e20ce50bca8360c3dba3380972cc38243da60b730b95837ac1712241915cc82acc136636990fe9828cc60b30acb04b58fe66126a0e3506c189e661b3a1edd060e4ae661c1239a105e885e443f920b8105e082704126a32610bf848666137a0abd060e4ba662f220b889b4cc32cc136609d30519837ac12d626189e4cc274c16e52c9984288374269331ff3195082f42713317f305e98242a61331f990bb18f2c417e52f198bf182a742ece1f1b05934ac6613460e1b0b8d8246c3e360ce70bb38ff22723316c10638832441791211995f48f5027c330dbd060e4b86619320b389b0cc5dc418112619920c82e0a74330d6705738ff226433080106b682da411d20af89a0cc357417f12419875185d4c730128199a1483a0a6033177105c04806610660e729ff4c5d5417012fe984a483544146127e995548236a77d31f1106da4afa63e360d8699f4c7c441c6123e984d18376c1076091b074d85c1c3f8e08e7044a839b43e4a08ad0bf149ba615920b889d74c274c3fa60deb053585d8c3dfa0b829a74c99a42d8124e984008386c1bb630e98b608344412913f698f618bda61bfa08929bb4c5f6c2e763b6994908252256d309a305e4829b4154a2c2096b4c20641aaa08a092b4c200414da0d7506da82ed43e423ca105fc4d9a62ea2096e9334c386c2e36091b0f8d82d6c42013c698751825f41afa0e829234c2fa410b138698fe987fca50d31ff5044f4c1a619460aa306048282465e2272893d4cfe2415453ba984e98aea610e60a0899d4c373415aa0b4d0f638271c12360b1b0fe382d9c590121a98400834845d5316c1070d8246c2f3608e09554c326c144d32a98fff829ac12d61fd3051982b2c2f962e289454c7f4c14e60c089054c308c19e13f298b758bca63fa63729852585b924e533cf105c04eca610020d670bb38246c3e360b5b0b8d838c472530b110b604a4a612da27810bf1484a61cda0cad04a44b8a6146a09f49b14c268c10ca0c6504a485f8c10760e9b04734b0a612360d669a14c7bf42ec5242993808242a70530aa105c04a0a65812)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xddb046d8ea9248070c5504da4e00e1c120d6506d282e947af93ffd967e8d7f413a6086b067583a0c15460cfd04a18b7f6154a08929afec38241d460b730b95837ac14360b89060e85d8c174a1fc30bc9834b414d922fd8fad8cfa460c92cfd875189df42ec60deb0bf58274c3fa60ceb04558d4941945277d87518300c15260c1d1dde8328a7afb09b905c4826c416f1257d875185cac1bd620ac98bec289c54fa0c9b04a88d9f611b60a30933ec7cb43d9a0e6c953ec7f1c144e091b064d8236c14620e3105a8893a250fb38a107184c1f63f861762903ec249c12360ea697dec200416221f111a744eef64542172a95dec37ac2fd609d30fe9821ac11562ed907414e6f61ace176704738246c3e360e9b05ad85c6c10760a311c528b802457b0e09075185b14137134bd975883822497b0b1b05b34e2f612e633e1051985b7413d60ca2979ec3a8c10e60a7304b98274c3fa60a330b95829ac13d6364d06514e4f6673a22dd06ef822043dda0ea319ee8b1343e723ddd0ba18af744fba303d0bb182fac17a60df30f8c4c0f61d4609930f8c8328c454209f293eec5b946f3a0a4a95eec29e4505133dd8f9c8b7747bbb345d05514b7761d4632dd1a2e8328c1c0a0d051b6e85d8c63720dea9b6ec3a8c182616e514548292a65bb0823162e48b765eba0aa30f75820cc101620dc9c6ec38241a620b310ff8483763e7229009faec5bf415b12f5d8f9c8f5726ebb087304b98274c1466285d04f58e5d27abb365d18ae8e5741b4230289caeca97413e61f1898aec2f744341215d84cb85d141d2d2e5d856a822d26cbb0b191fce8c97454bb09d31e2e4c97650ba082310d04f17617e62900962ec328c68bb1eeb04198202c5201285d875185cac1bd6298c9fcecf1a414d6379d8fe987fcc52013b9d84118ce32573b09dd07414ce761c12291d04c082cc42e621f0f1d8e87ce4593a3d1d10668ba761d460bf304058274c1066172b06f587bac41592c9d93d28fd3417320bf30ff98274c3fa60a8b0b95829ac549a08849d8ec2a8c3dd608330405883327a3b3f4d05cc89c3417e63cb11a404a4761d462ced074082b5c6bda1f3905cc82fcc3fe6080b04e987f4c1066172b06f5829ac3dd60aa306518a93470c92fed863a8240a6fdb0deb0bf58274c3fa60ceb045582a8c661a0ca29af6c3a8c7e9a1f3905cc82fcc101609d3041982c2c2e560deb0f75826e4411a27a50bb14b3b651da1f3905cc8f88478d128ed870483a8c479a382d1036823b43e720b9905f985fcc3fe6080b04e982f4c3fa6083305b982c2c1bd60bab0525829ac3dd609b906518dc944f4a0b890bb182e94152616e5074187f1413f9206d87048bab415460ceb0575827ac13a60bd3051987b4c16e60b0b0645825cc13720d791f528209471192ead875185d0c11863f2d04dc82c2c2e161f0b04e987f4c10660ceb0bf5832ac415b208d0bb14fcb61c120ea311168328c19d609eb04e9828cc16e6172b06f58286c12e60c1d0bb18300c631a0d650412829e42f260b89061487fc2445b242d0fe183074519a172a9216ca0b41d45382d981688332505b38cd0bb14c0b61d460bf304058274c10660deb0f7582a8c571a0ca291e6c3a8c7e9a1f3905cc82fcc3fe6080b04e987f4c10660deb0525839cc3dd60aa306518208c2ec60c130b7282414181138cd86f58a33613a60bf31066c7ce417313f4d87518b1343e720b9905f987fcc101609d30fe9820cc2e560deb053587bac15460ca3152685d8c6c9b0a930fe18d0441d052a4d87518204c1a86352507414b136103e174504f7491363d9a0c6d0fe38246c3d8e0967059182d326f1b09a306b38279c5ec92b8d8ba18e192671b0ea30fb9823cc3fa60a33045587fac531b3361060e4c6361c120ca3067582bac13d609d305e9828cc3da60b730645825cc12f209b11c46c2ec4511b0b891b0c82e02411b0aa306518230c3f860c1c9386c369410462d011e324cc3611860c23060e4f4361cd2096906b48345c12ee0a2f0480833b413da25b506a48efd43e720b9905f98202c13a6083311da839cc3dd60d4f055185d141c9e27a5175a829e414113bf5870483a8c134631750f9c82e6417e61ff304058274c3fa6083305b9837ac52ea0a4b053587bac1712176305518328c19260ba505498250c2dca0e830be2833f4112a17070f838246c16363a1891baca5d43f4a09d306a7833ac72eb082306514a5d6422a0c4e98bac3a8c4f4a36750fb28ed526ceb0e090f9c82e6417e617f30ff98202c13a60bd30fe9820cc16e60bb30525839cc3dd60b890b7282a8c10520b431c0848ed61c120b7305458ae14171125b58f9c886d2736b1efb0503836e41d0921b59baa87b3469692eb5913283a8c2ec622b504c98e1c4194522b58b728292c3fa623e49a5acbf5466ca0ea3067a8c8d41aca32650751885c413a63c6506a785d141c9e0b990fe285fcc3fe6080b05e987f4c10660bab053587bac19460a9304fe83a0a646b0ea3113285d8c42e209d305b9882541c9e174506a78369478c92fd587518368c4f4a0e4f0ba28353c17320bf30ff98202c46ca09d30fe9820cc19ea17ab0525829ac1ce61eeb05518328c12860c13040985b941d060905048187fc415ea0ab119e487b3a6eab0c4f0f668ad5276ab0c1314324ad5644aa27a507278ac547caa36150be282c94109e0cd917d28242a7cab1efd042782c946c2926559bb283a8a74ab0ea307098304c6b112255902a85f14562a30549a2ac38245f920b8915c28d72260ab317113ca481564b2a2b151b0a4be56194625a106c149e56422a089515cac5c1c150e091b074d8376c1c4e212892cac3a8c13462b151d8a885c413a60deb0bb18324c412a0e4f0f9285f8c1ace08e7048d83a6c3f8e083b1b40839b2412b0e0904b687f1c12360ddb198a4ec5662e20b72958ac33d466c9331584a485f24171209b104bc8322c17a60c4b05758dc92422b0ea50fd28f1941a9d36159b908252414ca2b2114e24c8561bd61762910ac81241b053c15872e82a72582b) (ReplayFast.packedGroup 6 0x3ed89a35cdeac17060d831dd589bcc183a282304ee8cf026f57086b17058b682775723ab13e582b341abd23ab860e85cac155609d3051982fcc129608cb061987e6410b216e905c085e8455573e0b061a4caae123e17450ff74f2ae1c120ea3059885cc415120e8f070085c047456172b0f95822ac13a60bd30fe982fcc10d60df3074585fac3f320b8306c189f2c3dfa1f191a4082a4c6a653a2b860e89f2c18d60a6b05e987f4c1a961ff3056587e642fba0e35061a821543e9a178e93e5c3a8c17060d830f7e827741806309896e5c2b3417fd35cb860e8b82c17060d830f7e8bb2a43970b930b724fb2e3e5a1fac9765c38241d460c1d0601827743f320bf30ff98274c3fa60deb052585d8c198a0ac50b724fd2e1c120ea30fff85f34105a0b6306ab85d5c141e090f0be783a7c15be09bf0bdf831fc14fe0c890fd18298c68160c1d0bb78b82c17060d8304018277414061edd0fcc82fd417e617f30ff98302c13a60bd30fe9828cc3e660a0b04858352c17560ab30f658296450460c35114587ea41b6e08cd187982152451726d3154087f1c104e091b058d8386c3f760b7b06b382b9c1cb23e0b0400830043d8226e305e0831442d820bef04e8823441b6e0ab919d24f82e119a08549705c21ac14d609d30fe987b4c3fe61f99042c85c647db1340b8b9587cac155609d305e9828cc17e60dab043582f2c3f560c330fcc8216417060d8304ee8c7cc170216e904fe4c7ce1d4217a117f64fbce1572176e9779c5bf43dd231209379c5cac155609d3051982fcc11960c330fcc893ce1c6a3ee31f1c4a3ce181a3d409879c284417a120f38435829ac13a61fd313b9c5cac3fe6309295b9c7adc1a1a1f5e91b9cf58453b13d7391908225413460aa514944e5ce3e720d8319d1829ac7f6632b29739cf6142d6d367385f987fcc101609d30fe9820cc16160a8b0525839cc6a6616e505f887ee43d713fb39c348daca5f670b730fb989ece13a61fd305f985f4c11563eb29ed9c5f6c3ef60949053283544127129b38f7d85fec177216f89f59c7e64548636b38fcc891a455a53ab39c1285be2556716e91da24cace10d60a6b04e987f4c2e561ff3060e82c643f3130b386068e6f241671f1904e9827ca5e671f99141287c624e670a69073482e6256670c0d1b314ccce12d60a3304d982f425a670bf51b904d4ce1b4a1f049299cec4c1bd539338435829ac13a61fd3142e85bac3e4536339d19825e24c671f3915194e8ce3f3a0b789519c2514406532338439829cc1ce609d30fe9820cc2e560a6b0b658804a406729d31f6985e3c101208730739825cc13a60833051985cac101609eb1a788307253a73ed304048e2f42f1d3ed3920c837ac45e238dc9369cbd04164d3ad38f7e85b6255a70d1905c04cb4e100222f91e69c2d8452a52cd38f69827cc1bd60b81120c85ec4141228290639829cc1ce60bd30fe9820cc3f960bab05358202c3f3217b118a94a54e2ec216c098a9c300448d208210b7487c6413ba0e831331827f264a709e906f48f14e17022c538b8c8307268a717bd05ff4914e2f7a093e9c29cdc8412912853875182a541d2a0d1f046f8377c2ebe08351cd18232c159616cb04e987f4c10660deb053587bac6cc92193874e82a727d271f99068c897e26d2709d30fe982fcc2fa608ab184948a4e1236378c9e49c35b41a720d53059e8266271270e5d05e14a24e14321fd89849ca84c3f321719042c837a4183927138706838c2762722a10f914ac4e18aa098c9989c2b5414992313854882f227a2721610b6182e326a2709c30f7c4944e1d461f83042187c8a6227088b06458274c17a61ed30bf98a84a74270bd304594a84e170209e9042c4884e1bd209e915804b04e1d4617d319d187f4c1c0639629809c20e412b120139fcc82e0a7fc70ea30b95837ac143621b1060e4af8e13220bc899f1c2b54196923e38fcc8311417a2179906e8837047e8a0e110bf44878e1a8a1f989f71c24d4104208589b71c7e44120526e385e08208413fa1fc5046c48b8e5ac60ea29e71c35b415aa1f2d045a832d41cda095d0fe382a74123609269bb1cde34124617e29db1c21d419a92b63864282d94110923638f968ee8a7ac732630bb14b58e4ac60da311914958e4c4635229cb1c5fac2ec52963971282f0417a121638b9182a8c108a0a229b31cc5f412d9266387518204c14261f0c9931c37ac2fd609d30fe98232c10d608ab1fcc4a18e3da617d304e987f4c10d62a8505c149e8e194a08929dd1c303462fa0e6c99d1c7b4c2fa609d30fe9821ac2fd636a29cd1c232c159609d30fe9837ac14d636a3920c8360a4d470c0d18be899f255470e3105ad85d6c11b6091b058d8326c1bb60d67051d87e1c144e17b50536825b41d5a0c8d15b48252246470c1d167e888542e553523875185d8c4caa09d30b958a174183a0aa312d08c2024c470deb0bf58274c3fa6086b0675822ac58220b829211c204c1585382385498288a5047093513cc838d240472f431be18274c678537c38465821ac4caa37011fc14cf0e1d46172b1561824d4159616cb0fe9820cc14d61eeb06c18328c15460a930b6e8a17255873d8905e08307417a20ab304d987f4c14660acb04b5838d43dba0d8297a1c3a8c4a4a2e25055182e0c1b06081304ce8b3f25a870d6d04d18310c1c860d8c94a1c268c3e26172505e14f90e1d460e03050185d8c61020c1c9521c2c641839324384aa82632448709a316418b7045705344385fe82a7248870e1b06ed8d80250870a95074a820d240872da104354fe0e59fa0d8297c1c38243db20cd90f7082962570739e5044a8db64190e0e51064d8d9f24b071fc71c808a80a5307358105734c60e4e420d6690c1c268c1cca0a530729828e41cda3b8105bd4ca0e411a1ebd065e8307259070d670bb38239c12361f1b074d82d6c2e36083b1d524dc0e1c121fff0fe285b941b4a380305d2826e419860b890716826c41592175904bc4f80e15d209fc9701cfe241812241505d88c06254071fc705138246c1936))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29d89f3bcafa4184d2e77862a83a326cef17b5193b85e1c58522c00993bc25b4708217b49e3bc282418122fe705508af9416e5287794ec8c89c2e560aab06e88274c1466087306198e0a417e123b78fe2831e413fa085910d282eaa736f08bd14dbc315415aa1f3490dbceadc6d6d3eb784e985eac120536b7862a8b9724d6f09d50b604eade716e2ab785fa8f504456f1f1b042d8b2de10020ae10bc083382716f0a0d1ea087c6c2e360d8706d38ecdc11a6093e9d9bc914c1ada0883181b825ac146609b305e88374410220b910f9682b5418aa2f010f9a87f1c104e091b058d8391c3f0e08f50bda820f4506f0a5d043e4c0de17060d83067e8200c6faf1f2d073687f1c104e091b058d8391c3f0e0801056a8315411ea17b50430828842d812ed78f96823d26daf0b4505668e62275af0bd106e882e0c1a8a3b57070483a8c10a2365705c48249410261efd05a48d25c5aae1f989dabc382410b2175906288242412212d578b72821643e321ff905bc85fa262af0b4505de8a14a7caf1fbd1d2488e126caf0ea30fde88e14119639a304e98380c64292c579e698200268af0e0905b985dcc13a60bd30659821cc11660dd1144b83022772f0c790f914ae5e7b2e085899cbc7e64632e08589ecbc2f447d26309317998370416da17e898cbc302414120da10be082e026d2f0865044a49a5e14d20e690657883343e723d169e4bc29a47a1a0cae9a4bc7e14188a1f191c8b4a25e3f920c50984bc382415d63f8905e985d241b160d249d8bc32bc11a61f390bcc8f45e1a8a2364968bc7d2410e135178b8d87c6c51e539178bf485e62522f1ed30b958ef9a422f08cb056585b2c13a61fd3041985cac14d61eeb060e88ac41b05341786ee83072482f0d23054e4e05e58520b5a940bc370c153930178f9683932402f0c0905048bf9e1c1209b105d88dac277cf0c1d0faa82e0267cf09a105c048f9e48322be506f54b79e11a633bb10dd88b8a73cf286706e84a79e79ce31e7960982bf450c53ee7846582b2c734609d30fe985cac1bd60a6b1f214f39e126a0e350fca8ffa249cf33bb10dd89bcc183930e7840085c6c198e16c1053882e324ecf0b5515804ed9e1c121fff064082a041d0216e104f08378413120e17058b82e5c18ae0b57046b85b5c17ae0a010580834243e121f3917534d19e11222ba69233c30743dba281a9433c32cc156609b31b4c8274c3fa60a330b958c162574f175106184ce9e1d460b451cd3830742dba0c03106d4e69e1d460b6d04ce8240c15261f229753c2514754e08d3041b4ea9e77760e5719138b104182e1fa910a488c9c614e174d14834c29e6cf60b83053587f4c3fe616eb042c87e74154608369193cbce47c4e252711b2820da4a4f1f99041b88b8c13ba0bdd17ca4f89e2e9a2287067e8809c58022307064b4c89e19660ab304d98274c3fa60a330b9587fcc12d63e449013c85245e7236c716e38225c192e1751044888f1e12da3dc793f4830c25b8f1efd1a2387e6410b20ae905ac88574528e0b1910214db1e1d4609a317c38225c3dfa34470fcc8216415d20b59074b8a51c10d609d30b95837ac183a1763064b82c641926230704cb85f8c3f4a1f251eb98d852528f0ea313e5830742e561f2b04558274c17a61fd30425837cc2fd622450f8c4d11e17e61ff304e987f4c2e560a6b13e5830725f0f08911743825b4104e0a27071382c6c19360e9b04bd8236c150e17d906188225410720c969743c2004114a0ca51ba08d0843e362afa9143c20046d322c41060b87ea442920c97055c88c1c5802096d0fe38960c1236176105b089602460f08010bb38b20c3e36176105b089fc2520f080117798225c6cf60b831b4c821ac18d60a6b16208274c17a61fd3060b8f3141bd60bb306958306c14e61ff30b7587ea442921f99042c833a41bd21f9d074b82c9411222cfb1bbd8b0041ace1767048d87c6c16b62afb8b8d830c41c62086114a94b3ee1d46215d041b87c8c10460ccd068285d8c68920bf09bbdc25b43f8e082705138389c12360b1b064d83a6c3f76097b046d82a1c17b20c311809822526cf70ea3057e82674173a085905f987fcc101609d30fe9820cc1bd60a6b0f7585d8c1b060a930f91820da777731bb1b9d8ceee4b760b831324829ac10ba3dc892ddc3674173a2571049a4c6ee5eb63cba90ddcdaec3dba09dd15e04daee1b0639a30535838d43fa617dd12504f2ee7276273b06c18e68c14d61fd30ff987e642fba0e351b9dc2b34106d273b8f6e827743f3217f3060582f4c14660d4b0f658c5aa72770c1d0b95822ac195609d30fe9820cc10e616f305f98222c129608cb043585fac3e161f99042c82e0c1b0617e907518fb6c1c6a09351eed85d8c1c0633809eedc3a8c1c260813042a87ec416f217f10602826e27db708cd042a830d43f6a33809d6dc3a8c13ba0c030b6e87e6417e6080b04e9820cc1bd61eeb106dc5d8c10261f2297adc356469363b9b0bf285c5458020b670fb382c6c1936177b053d8396448b60a6b04b587f4c14661ff304d987e6458820c97048c8305c68b71751061c4916e1b0627cb040183074192e172b051c8274c123221089dcdc3a8c7a36399b05c18360c4f961efd06c98d09273371fff0435829ac13a61fd306e582cac2e561ff3060e87e642fba09dd053a85cb26937174d198d821ac14d609d30fe985cac3fe60acb060e87e642fba0e34998dc9f2c45c608369e8dcfd2c1c120ea318f5826241bae0a01100d821ac18d60a6b04e982f4c3fa6172b06a587fcc15960c1d0fcc85f7462d5281b842a830d260371f1b05034806e17060d8313e587bf4183a172b04558274c3fa60bf3042585fac10b2176305ac8872a63d70ea31e558d1ac2dda0863133587e6410b216e913b58360c61d60b810f698274c19d6326a9875c5e8442d609d304a58232c62d5276b8435831ac14d609d305e987f4c3da60d4b056582e042f42316b9555838d242d709cb06e585eac1d6a31f29335c202c10661eeb1935c944c17fd226b8fcc821641a32) (ReplayFast.packedGroup 6 0x1774b1e0c20041ada09a30f8e85df43efa0a8f0f6687cb410da1fc7048d8386c1c8e16c104a887dd2c38354c105c791302fd83080104d182abc2ffe36df0bf18359c16ce176704738246c16361f1b074d82d6c1676171b041d85b0412a20c6122a055306f18208af2260c7b34788178c18400835b41346674105218390c3d9a1f2d043687f1c62fa091b070d87b1c8001674184008268c2fc6261f06b382d9c11ce30b30b608246c16360e9b04a88318416b60b3b041d9150618621f111db4565061ada09a3242085c743e3a0b7d0bbe87df413c60de304eb82a3cf48156418b958202c2d965b80bd20c20043d9a096d128087f1c104e1f1b048d82c6c2e360ddb072387e1c2d820bb50f888252414a20cad0fba521061002438105f085f84186208db064d8289c9f031ecd04b65de0613a61fd305f98232c11565b819234821643f320c1d041085f7414694381840091a0419820ac10f98822c419620b8f06b687e3c403e0cf70f96899f43d9a1fc704138246c16361ec704938231c5742281706c651a06100209a33440830b4145a1fcf0b6f829b43f8e0a27048d8326c1c360e47046d85b0412a20a31073085dd2d103080104d198c04138a0bc5066787c7c4cfa1fc705138246c19360e1b05bd8236c2d82095105188298418720e6eb180c20041ada590106ca82e541ade17510f6691402ca0308910ffe51406609e1f2d0bba5640610026c0106a091802e2030b71045483024112a0a730be28bca2dc031751061c830c43dca1f111b0a518064cfa1ecd12808289c3e360c9b042d8236c149e17510470828c2d8030d6d04d1897fc14860e431351820043e5a1ecd128087c6c2e360dc72000c5b0418c2094c97ffc2d3411ea0a53049e87c0a57ff0a3107188294448213dff872c8252414ca0c3892ffcfcfc52fe1eef0ba88ddfc14da0ead17bf830c416b6175b048d82c6c1bb60d67051d8252456d20ab107388a0a413d21fee97bfc7c4446fd377f840087f1c757e091b06308960246ff0801075682ab478fe094905308f5c252ff0801130f85b0418c20e61185f8328c2f861ecd0f968d9247a813c7f86b68268c11221f1104a48376c17b617db0fed820ec12360b1b0f8d8326c1d3617870bbd82c9c14f608e7072c85f8c1c720975058182a741caa26bf86fe826d2757f1fc705138246c19360ddb046d830c43e22094905328f9c2617f3f890be08d1727e7f30b304008c5f4453e096d05ad85d6c12360b1b070d8376c3f760927051d82b9c2d82095117ef8268c14da0ead0556825242fc60d490f8887f8c55463ffd067e82db459621f9510e44bf7e1ada09a30f77829b41d5a0aad04a485f8c3e222b691551832342ffa0dfd072c82a7415323cde9b6fc268c19a60ad3055785ffc737a17e29e6fc7c4418620b5b0bad8236c12360b1b064d82dec3f0e0a27071c8efa412ea0a6c99afc202c7d65235f87048ae7c14120c0906d888ee440be2cd305c08b60413a60c33041482fcc1096086b051985b9410b20aab05ac838943dd22ecb07414817e1c120da10bb887e6417123c9905f94ae7e10e60e7304e9820cc3da6172b040582e0410b21f990f748b14a7d3f1751174fc30c411b60c9b05138ddc2553f0af50baa838d2453f0e310518825445f79349f870488c7c15460ceb04f58fe2413a60a330bd8836c43da60b7304b98a232463f0e0905a187d0c59fa3491103889e247dc23db10bd8836c46d61361f97a085fea4c3f0e1b0b8d88be412361f1b05ad830ec2f0e1fc70bed85d9c580221ee900fc3a8c45de3f770551882342e86176312be85fac3fd609d30fe9828cc10e617d304798805a43df0a6d0756825243e220c3115b4835d4191a3be89177c33ac13d609d3051987b4c12e62e029477c3964187130ef8f69830cc13a60a3305f982aac10b21f9906f48a90a46df083b1b9083a6c11ce2c0092b7c268c2fb60c271940830b43f593e6f8ba888f125cdf1f99068c8a84a4cdf1ed306198274c14660bf3043582aac7bf208589237c212c1496286f84e987f4c3da60a730ff98ce5a6f5f0e0907518a2bc2f9a1fcd04168355c141e08df05df85efc18fe1fa305318f5043e360d8706bf8234c1a8a176f065c82ebc5de6340b060e82b7479c528af95978337c17be3d410f8d8361c757216d110db4acbe485e3d2f073f888ba7a5f252f1c978383c445d252f856b8ed9a725f312f0fdf888ba625f222f05bf8234c1a8a1f6f055c832e4176e280f0bd7488be7a823c2f8f8d8b0be1b0e36b69a17c25cc672d242f873e85b5c111e1eff04a28af3c10ee0cef065c8f83c10dd2bcf855c833ba679f1f1105888d8027b9f0c3d043e4b73e163609c712e7c7cb4662539cf8b95837ac7c8531cf87568ff12439f08d306a28ad1417a20dd11ec78e33c10d60a6b04e987f4c3da61ff316a74e33e1b060b831d6d8e0145a9e0bf304058274c1066172b0bd587bac734e0c1c96a7ca40443c6254f86e083a841701294f85b987dcc11e609d30fe9828cc17e6086b045587fac48320d8305c18e9145b09244f908c822d2709f0b831427cfe3c1d45304f93908391a409f2f0f13c74fe3e5e1e342897c7c38e41bca0b3893c7c3a8c1966369904e987bf464293d8f9f078ad1417a20dd11d87821443f2232f714ec8d23c14063e43060e8e01414d60b810fe987fcc48d1348f86c18ce8c14d60b810fe9837045b913f0f939082dea5e1f0d8305c18300c73b13b0f86f582fac2fd609d305e987f4c2de60bf306f985f4c115629d915cb4f83e501e2e0f920c837ac2fd61feb04e987f4c14660cb31607c5f4c11e60bd1137b83742501f322705e8837444fee29d917798d72a4fef08ab055587f4c14661f73061989bda5bef1f9907508a84a4bef0deb0bf58274c3fa60bf30be9822ac53b23092937bc38241c220a1113a24cbde1c1208ab055587f4c14661f73061982e2479020b80907bc7f244d093f778b95822ac155609d30fe9828cc10e61f7306198805a5aef0bd106e88384414223f4494bbc85dc62ef17bd0657485de48a6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe47043387e1c2f4e08db39f89b1c43ede17510bba830c41cc23928b9f8c35b411060ab90b5c9d7c41b6a0bb50bae87ff2ebe30801044182c442fa26aa10b60567c62fca171528f887b3410d951f185138326c11b61f6f211085d44f2214ef1840092dc4118a08cf058f85e7c14be677137b885f942e2a2c0106b382d9c2ece08e705378246c16361f1b074d85d4416b60b3b0b8d820ec18620b110f8885b0472420948b7b8c7b3412da0a6f055c9ca42cee37b71055c829baf6e3779129d88b0049f014b71aae882d4c2fca0a150b8a8334c15a65970b6b8c359c11ce3b29048d83a6c16b6083b15ff565c613464c312138835dc2dee0bf704478263c2fc60d6704738246c1d360b5b061d820ec453e1f770ba8949849e622f7f2e58509c69b6276b125189e1c2d8e31fc705138246c19360e1b046d8f792f0e30d6d04d191ec4193a0e430b7185ffc453e175b058d8231c3d9a61c126b082ac4648547b186b68268ca7622c010bbe823f4d86153b186b38239c12360e9b05ad820ec70114db18400835b41346099505ca87c7c3fbe0e3f070e85f8c1ace091b0bc382e9c11060db53280826d2ed6309a3295882d7c2ffe0aaf06ff9fb042fc60b111b1054ac6cc227e31289887b34f6615cb184008268c2fc60d6705b38239c12360b1b074d830ec1676083b27989698412a20c61293083aa448214f31840082c441c42526105e48b802f6636b31399885bbad663633106779ccc63e5a7291043658cc6100209a311b785f8c7f020d6707568246c12920c3b0f889498417920951071096982a26308010620940828263449105515f8c6199e0e6f2eb085d4417021f2d0f6683284b4c2086d05888f71a94630e6f0ba8828c43e5a1ecd046d8aaa410d96c319f37833ba986317cf074f82b7c2f7e0a7f15008359c16ce176704738246c16361f1b074d82d6c1676171b041d92f441d5a09490bb787c442ea25260a5e8c20046166176f0ba8830c416221f110b608252418c20ea8aae8dfb442f9e0e9f056f87b34e3a169d187398302c672d71d184b68fbcc566672910bb75fb4696a20b5f2c6887b34cda256d1855c87bbacda30dff040099344115e0c4106a08f50446de096d0f8d8289c10b60c9b046d82384701154d1845282f62c9a32b3304b69ca443ddd58d18400835b41b2a0b950fef838fc3d9a7fa133a857d4615ea3ee723308a79c4ece0e34b3a8c8dbc609e094905a883ab42ee94b518400835b411a66611338887b34aaa20d9505ca99a841add55518400835b4eca217690fb48293c7e1e0ab9133e85d44144e0c39064d8279411b66e00bb28d3e44157216b92d48825b43f8e0827048d82c6c1c361f87046385e9ca922080106b6975849ac20b81067782ac4194216c10588825544d9260518bda82d7479417f9185b582b0abf23097104aa82e329f236b9115995de463f8e0a27048d8326c11b64b60adc8dca4412d96b9184b687f1c104e0a27048d82c6c19360e1b06ed828ec118e0a67046d96a44a92252913948833bc10020d6d20b0832842d8221a92f8882c441862327705a882d7452860948ad48c3824d5230d310598880cae5231751307054a461002416126b083284156216c1058882f247281549196a182ac49ac1449190798230c2e862cfd12be8ba741d0609d3042c836ac7c055f11a0b09358419420ab110d489b22ce2308010b7b8333c3e3e5d61073782e0415721751133e832843f8e0a27048d8326c1c3608db0b609e44616220c30ac88c33ac3dd6411104e9820ccac820b80a088c33ac3dd609d3041985cac10164a61060e59846b4220c3310388c762b4231ed306198274c1466086b067582aac19460aa31526826746261741186b68249c194e6a60a208c5ba43dd22b00ac08c234c78d2086b0635829ac13a60bd30fe987b4c3ed60b6b053985bac60d167e18fe282ba410b23899046c5af862ea260e136f08246c1bb60a6d0756890447d3d6de1840082d6c2f0e0ce7061882c443e2208912d3082984cdc20b670fb38239c16360c9b074d85dec14f6083b1eff59b861ada09a3053682ab41d5a17e304a482f6c2fb61fdb058d87c6c1936177b0593829ec1cb20e39061c825d416061ee5054e885844d7d60e185138ddfc19360b11046d830c29ec317e905b687c62aec30a650f8159d8615720b6ea3b0c7c442e4a0e711c785ad8619321f3ca5b0c28c41c620b110f888910c10017d618fb385f8abac31ec12f505b5861016342ea6b0d26847f120ca305519a584183a16dd13c45a58616da2cb0a4b0c27ac48c171618f8c87e62a2c3099d0741585863f4a0e84a0b0c2e043d825940af30c7eec16f628eea730c2ab4ecc31703047a5598642c2666186fe85ed28cc30af51f738aa7ab4c32ea904005a9863e7a0a9ca530c5c643f3172619f87830e2a4c3171516008e05c18617c61962b8b73c1a356c61920c931861bd617eb04e987f4c10e60bf30be98ce5ad0c3096d0fe38309c12361f1b070d9fa82ff431f111ae057e8610fa1f34b7d0cb15c61654fa1840087cc419620b8f36d051e8610020d6d05b388c1c163617690fb485dec68b543a18bd88fe24934265a0b6d0c2f3418aa098d17f88f502cb430aa30fa182d0c183a2cfd13c4526867752172ab8d0c2f34a3433d41117c87c6cfd432c57161757a863faa46a1120c837acef0217eab350c5d448a0146a1ad9085c54157252a0b550c7dd42eea17d50f8154a861cde1eef06b7833bc152e08011c3c85bbc149e08f70fb787b343e5a22f9185f85ba44a0216c10651821643e360bd50be18202c1b8e0b4d041982dc473715b218400835b4134659410bf28345419a60ad32110837143f2e09f7066787c7c12be1ecd0f96821b43f8e0a27048d8326c1c360807072387b1c12ce08db0b608254417aa08f505188318414c20a8505a6824f41645422184008268cd042502105f085f84149209d70feb830c4702e17e2b410c5b7c3fbe0e3f226054086100209a331e098704185a0a2d068787f3c3d9a086d0fe38246c1c360e470b608254417aa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81505578234c9e717f39b63095ce4155e4f39900f910e4129d57398f729f8e4129e3f771ea087c6c140e753905a782a1416e20c0914dc839cc5d423092ba9ccbecc61de7348b29cc2ba410b2282916c282fcc176209d315cf87b4c402d4139902f82e02fc7309a30f92825b47e1e1fc7048d8359c2fc60a4f2d1cc5c0c14716a3984d188fa412920cad073687f1c12360b7b06b3830e42fc61f2910c182d328873361f0b7c8c86412860ab113d45c0e63ec22f41042d580e610020d6d0b689dd64e3b217690fb4835dc119e17cf049787cbc139e0d0d04a287ce4dbb163d98f8d8361c1b4e087d19f15b766d8c22af9055799844a9b20a4f3e6c82d3c3f4a175139305c76610020d6d346c826541b2a0e1d068e8adcc3ebe0883147987c6c1b0e0da72fd05ab662e561ff31f595cb66d63209e906f48f14c3f317cd9af8c8facab9b31f99042c8346416322212aa6cc5cac13a6087305f98ce5ab1b32ef31bd55a36681b20c0d33b082dbcb7222362a06cc3434e3417f599a8b8b15abeb30ab911b15bd6614e63396a7acc35942e097759875187f54d2b21f8306eb83a3c96b16b5984868f50296b309450f9c82ffc11a60aa33eacc33ac3dd609eb04e9820cc14661ed336b051566121a0891143e5656610220bc8b4acc3a8c8cb20ad70f8785db415da17a3063187ce4128a581104ff5596610d6286f0535519663ffe51890fbf833fc11ae0cd7058785c3c185e099f06cf8277c137e0dbf0f9c9e16488b30ab904775e16610021fff247482bfc11a67de938cc82f94182a498906ed82f6c2fb61fdb05a28246c16361f1b064d9984416b6177b0b8d829ec403e17ef047785fd42ea208310588822442d820e59061c82264f131719984d187ffc85321ee505a2823bc2fea6d71114f82d6c12361fbb100f85fbc3e4a0b250bf1839642e063e6ea14cd50642fca7d18ae4cc2a8c194650e91526826742ec60a9307415e2663ffe0e1f2f8c8a4046d660ce92c888a6cc12860aa2af8cc2fcc101609d3041987bac15460ca306118208c50b96b1984058ba7410661743116258c6616060e3d069c5f4663ffe0b451a4f823bc2fea1751117e88a7c3e360b5b046d82c9c12360c9b0fdd8205c1ada088322e4953a4bcc20e590b69824647cde1fe30fcc834f42fe6080b174e82a7417a60833074e82dac3dd633f0aa0cc3a8c3ffe0b45047785fd473ca224315c188a7c3fc61fa505ad85d6c1c3e091b058d8376c147609490f8891d84179217ef05588dfb445de49a127045f7a62f0a0915068a827943fca1fff047785fd42ea222fd36b888a7c3e360b5b0bad82c9c12360b1b06ed834ec3f760b7b051d82b9cfa925ae986b68268c1cb25e61049c85c0c1a7a7ce98bf182a742d862f68a674cde34e9d30dad0bf1553a63ffe08ef0ba885c0c7cde45c9072c523a63ffe47690477543a61d460bf30ff98274c3fa6172b05358a93460fa0c1cb3b4c248417f1476984a2820041ada1fff0ba885fd4af521f1505f2830543fa2498906ed82f6c2fb61fdb041d8246c16361f1b064d83a6c1cf61787067385dec1bce0b27053d8239c9f520e592c3487f6419d20921042c8a0a4b4c20bf306508298413a60d390f6982c0c17020a9d05d887fa42fdd586986b68268c2ffa0bfd0bf182a742e060d39059e9bea61b5a0d52a7d4c35b4f89209a2abd4dc32410020d6d04d187ffc11066c6122e487ebc9f927429057f998449ac240a939949d2a418620b5b0bad87d6c11b6091b058d87c6c19361fbb04938359cbcc208a706d38321c1cb20a61044a824e4b4c208530581824841a4217e3054e831f416260d13066e5d2a610020a210f889698412920ca10be482e042dd20eb116c28a6028153080105bd823ec12360c9b05ad87cec18620a210f889698412920c613cc45cca610020d6d04d1938a418620b5b0bad8246c16361fbb04938359cbcc21f87072c8298412725a61058185c0c1a420a9d333085f8a9c53080104d187ffc10220a212d308298418720d39062c839642e0667e1053d85fbc19361f253eb05d0a610020ddb05ed87f6c12360b1b064d82d6c2ef60a7b06188396414420c390530969829f930e090fff83a943f4a0e1f17d99d7243ee20b89051285b9410960a4b04e987f4c3da61ff311355d72653720c09171c889aa8b93080104d18224418620b5b0bad8246c16360ddb069d8359c147616bb04bd87e1c15ce54c90f7285f9414ca0e6504a485f8c2ffa089305e4959843fb21721067c82862a9931fff057f9f524cc220b250bf788bbc826170c98fff8345413ca1fe52f248224418620b5b0bad8246c16360ddb069d828ec15fe08d33ea45cd267d6653498405820cc1ce62016bea4c7ffc15fe661126b082ac457c6094905d683aa416e216f11ed88387c69222cb11b5989a8415455e4986b68268cbf1254492cc482d6c2eb6091b058d87eec124e0d670fc382b9c1cb27c49849c82c0c2e060a9d2b3085f8aa8930801051087c44b4c20c61053090e2418720949072c87f6c19360a7aafc4c200416f6177b048d82c6c16b60bdb0618828843e225a6104a48318414c24389bac4830e411f60c9b0f9d9e622eb130e59043d82c6c1676798985d683aa2b31317510bfa830c293130ba904d482522a3131fa9060690626128a5a88bf44c200418c26689180d8dda2ed130a6d14c18fda2cd1308010630829841b095a89a04485b841c2e0b1705cb8315c16ae16d705eb87b34b1120a15066982b4cc6625088bc44c31842d81588984b68fce4ef227291064b542262e2a53b116005022610027909370487e2410920a8f05c782104128253090bf285c5419a60ad3211054c263d9a65091ea087c6c10b608e1047b85d4471420a30b284c2ae411ed45098ba888f1af213080105f085f8418920a4904eb87f5ca4c22e9f055c82a5adc131f3939045382665061762bb04c246c16360e47049387e1c3eea0bb505818d10ae413080104d193bc4185a0a2d05f187f3c2dbe087f0fb18338cb3e20a6d0fe38209c144e091b058d8326c1c36) (ReplayFast.packedGroup 6 0x1ecb1cd18274c17a61fd30519827cc2e561ef305358302c17065c9505b682e742f320ea10f8c57256648a23e2b64ac24d497ca0e34ba4ac3a8c568a17631f078ec3af12b0e0905848227c4de67d15358a8274c3da653e52c8a87fcc18161fd3051982acc3d960bd105e0824d2d62b0b33065982fcc11960bd11f7182442fa2b39f92c8a87b4c13a60bf30465821641c6a1ee9339256456a7ca0b810ff98302c3fa60a33055987b2c57895e1592738ad147c1e3b0f120c5585611a62022b30ac20041ada088304ca836541c3a0d1d2fd087d7ac42b0e090fe282ba410b22d850ff982e243fa60ba51b945105613226014bc0ac2b545dad581586f589ecc2fd54815875187f1415d24014b00ac2294179140158b728fa1478895fe5867582bac2dd609d305e987f4c17560ab305358b5dcabc94be585e8933141ba153e5842c87e649bca0ab30fe982b2c49e54de585e88953c1ba155e584fe82e0acbcb0ea3343285e14a3ca1f83042183a3cb58951e58f9c9ad9419ea3d410f8d8216c1b0e0e092db29eb9415125864bd72dd394196e0db73630839dccc22393d2a6c9f364e5b208b70ba287cdae9cb1ef53c7291d9448de74a4bc72c2004167e7d5906bf8234c19460aa30be18250c6d6e33c9071087d843e5a0c6119d451d96acb26c613a0256d963e1e7cc4b5b2c3a8c9aca097d06be87c3c3f6e0983043588ec483494d65a2b282bdc196e6565b3529d2928acb786520b2836dcd8c20e7738b2d984446ca490519cb505961c120ea33d3296994d8ca79b904e987b4c834a5404bd32d2994b4cb08d306bf9d69294cb7c653cdc8274c3da641a52b525f1961c120ea33632c7f34105a1fa30531835fc17ea5324bc32c3824b0cb0e892d485a19617ea44a4a432c352410e17065870492e9414120c09047887dc417020eb105c482dcc13a60ceb065182a8c18463b9ca5d2c25cc146609eb06519531415457da585228f1dc68ae2016a6d2ca58c4c9175a5920c8f2c4f37165a58f69830cc13a60a330465821ac15562012a8d2c7fd4139d61a5875482522834b0a6b04b587f4c14660a7304d990a92ad4b39cf06c159a9610960a4b07258274c3fa608330f69829cc1d6642a586049ff1414115ca592379d294d8c23d8eba52c38241d460ac51262512961c120ea3315c95094e78a1fcd04168283c15be0bbf063f87e8c14c60db7045c96c92ce4b0c1d148b85f7460915b2586bf8234c168a6e252992df5649f8a0aa306518250cf24a0b3f19dd824d41c6a0ddd1f045e496161a33c905588a0a414121f9d06398d02c17a66bb93fc85b8967a821ef50f8d82cfc2e360d8706e39f56415460ca304a185f0c10020ad50f968dadc67920b4d07109e222a84b0e09075183314158a0af7065b822e41abe08d305a2891bc2dc97fc585e88374413823828a7e2c232c2d961ecb04e9820cc14661ed334e85af1610020e2133b45cf16eb8a1f0f0747828dc117209452d485b716168a49050ff85d716128a56c4aae2c38243dea39e714338c8cc59b20bd104848f20416925f510bf882a8417020c511d098374aad8b0ea3296287e0c10865ac5863b822e4fab208a305ff54b16e98a1fb7045c9f316acb23c690469827fa998b0bc119f35d3163e7264c4aa62c308c6eb964c5840095e143d8256450f5b839dc11a649050b9b8f5043e36171b050395d142d817745a8b082b0aae8b0ea30504830241d620b7138a282dcc3ee608f304e987f4c1466086b06b5833ac11561feb05518328c549a17631e7882a4ca2c17145870482e243ee208b70fd2822641b0a17c3185f8328aac8b7c45120c837ac3fd609d30519832cc10e608f305049011418117c45a7c2829cc3fa60ab305359d01417a209c106e08a0a2b08b0e0905c48304479021ed10b7a83142808b0e0904e083ac440521ed0a7c2c2824c80a0c08abc2ddc14f70a6c612b425ee162e5608ab05559268413a61fd30519832cc10e61f7306198302417020e090bb8969e417117985870483a8c16e6178b05c485d24b4f20ab3075987f4c106616eb07258db92ad0b565939429221417021ed304e99d014f37172858439831cc14e60e7315cf8274c17a61fd304199d0143da609f30f7982acc10162b96a442c382414120c0905508368440be1f9905a4900143fe57705873b8234ccc220b812482838241d460a09060485dc411e23397102f82fcc3fe6080b0ba48274c3fa608330bc58292c3dd636e4a482c21cc12e638bd04e9828cc13d60aa3179e8a1729c0b460504b98e2f414664960a302c382414120c0906d885dc417120b7304e9833ac44920ca3060e85b747dc174058b7a9501690f25ff8b202c38242f8209c10758821645b0a0b890ff987f24800b1fd3055987b42bff30e0907519d3e410e60c730539839cc13a60bd30fe9820cc3da61f3304f985cac2f5617330f7982eac15660a4b04058facc10b21f9936bc9ebe418020dc1123485ba43e321ed104ee831441d060a2904fe91be61c2616e4bd7cc3a8c573e0b810bf485c641d420b9d0f6883a0c1222090305c98c212e9f30a0906049ede43da60dd30be98274c17a61fd30b7982fcc1be61f73042c87e648af217c106d088ee446be4f60bdbccce5c17e61ff304e987f4c16e60ab322bc969e42f624138b6bcc38241b420b8106e08a25c3da145798704828241812527904e987b4c672e17f30ff982f4c3fa60bb30559969e4171208710fe4827043da15a79870482d241d6238290f68549e61c120cb306d982fcc672e08590fcc8374c2f820da105e9821c4116609091742521e61c123f77329c9aee414120c0904d882ec440be0b8116c087b4c3f92082904e988212d773087307398274c10661ed304058c24afb730801052082d047a8275b98f8d8216c1b0e1f612d5c5e6e61c120cb3043982f441ba20a09060482d2413820aa10fe48b6029d730cd104a45dae610d6096b04e9828cc13662d76ad5cc20041ada099506ca822d43ebd62b98400835b416d217690fb4823a41aee08cf0be7824bc3e5e0d37045c82514fe72))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x646d87048362415ae0dd71db35a1b619fa3276a436c20041ada09a30441831841cc22ffeafd6c2b34d2b16fad848d87b1c4b9d77ad8f8d8371c4b9d67ad843e82ad28f5b77590bdb5eeb63ffe09cd0f9f5aeb617120eb105f85ceb6159a0d7ea9d6c3a8c3ffe0b2d06d183a4c1b2677450f915d6b6594a1762aad6d66b44082080ea2d6c7bd4439d79ad85118e4cab35b55b528d6926b63e5a0bf51fc0546b6f91a0b3f045f8227c3d7e0ccd2b568873cc11956ad867a8f50445f21f1b0f7d85fec1a0e0b2705538369cc51a78b51f87825b43e5a318316998c13c3f8e082707138246c16360e9b069d87eec13ce0a3b057382a1c16de512d0435829ac12d609d30fe9828cc3da61f330b95829cc3fe609b318498facc10b21f9906f78307cdaf2542d05f8839541b860ab11364544b68d9a09e50ff2968b4e89a08590fcc82ba42dd20def10bc85d14183d5a2d8400836bca05a542d072a82ff464ee0e9104c885b0412921ef11012550b61ada0883053e82a741baa0b03069183264e821502d8400835b4183e1f450bdc9af341d3a0a9d06ea82c0c11ea08d106688ea12d79b65cd05f987fccc76a09d30fe982c6418460b0b054582acc3d724d8cb2e6c21643f320b19060e85cac3e560aab04e982f4c14660cb3043985bcc11660c330bf49b5e4f36946cd84d196534a19a0daf266682254114a0ca504a485f8c19a237a107545333613461ee507328d85457c617e304c88d2842ffa0a8d193b543361d4609a306ac83964fa9a1ee50fd2839946c2a0c1f05dc85f8c1a9258150ff185d8cc42a0def21a6c39c46a257d4d84d182254e89a08590fcc82ba412320def2d1c8fe92b29b0d6d04d183794102a0cb906d783964e89a08590fcc82ba42dd2091906f7885e4183e624d18308be3c153a170312ec58936100208d1066885b0412920a91131c5d13617e617f30ff98202c13a60bd30fe9820cc16e60a0b058582a2c2e560deb06798242c19160d2b05b582acc14961eeb052c96634183e48150f5c95634183a0b19061193636570a65b5222a556363dd23f5d16228284442f1598d86b68220cdd1a0e9d053e82a741baa0d2305819ad82dd1b09a3060e96a341d060803176587f8c6ec55a8d875187bf42ec61fc31b81926d2c51b09b7384682dbaf91b0acd0466827fc1afe0d5f2c4687bd41cee56d111b156236f01a08593f8687e62e11b0ab912c18aa02c11b09b72fac82dbafe1b0ea32e06899bccc1a6e0d060e85cac3e5608ab04e982f4c3fa6087304258252c1196086b06f987d2c2fd60b833f06830d42f425e0d05c0833542f820e0305f885d8c140a46f8bf06c208410a95e0d8bd087c62dc1b0b9d042e82fa47c723e56b306ce5cc1b0639a304358274c13e6172b0f8c830742f42085d061a5703613ba17dd0b8c8ce8c73460c35041082e02f01b0bf30bf987fcc10160c0b04e982f4c3fa60833051982dcc15e60b0b0bc585d2c2e5617ab06f5833cc1a960ab30525829ac1ce61ecb05c18360ceeea384f2b52927d418065af52dba8b1e4e9e949f5870483a8cc76a090306ce82e4c1b260c350b728335413420ba105f8824a466e15af5875182db43dba0c0317658919c186a0e130fe085b94528217a4ba7ac3a8cb2ea40750bdc82db416321edd0f5c8bb2c48ce23b5061a8384c14261fc105e082b22eeeb0ea3053196dd41b6e3ef311b156dd673420bd13eba82db43dba0c3505e082152faeb63b51b718367476c60c34babac7b4c6746380504e98277442115975870483a8c5f6658151cb99eed417e617f30ff98202c181609d305e987f4c10660a330ba585cac2f560cf306a58292c14d60e730f658f90c1706407505b687b745d962467061a8384c14261fc105e08a5044dd14075875198ed412060d9d05c982a4c6ce60c35047883352f76b08590fcc82c641a32221311b187cdac76b0bf30ff98274c3fa6172b05358f1a4183955b596e582afacb6b0d1904788ad8af36b17c105f8566d6612632aab4dac7f0c936b0ac30f915c6d614461f22a8dac7fd4445d61b587518c3bc5cde0bf30ff98202c13a61fd3041985cac14960a6b0f7587c8c2e8608c30bb18bb2c1b4a0e8311db85b92996b1f9926f282162a96b091b07438dada896b1f5104a45e2d62dea21ceac5ad795416a617e50b8a8b0041ace1767048d87c6c1d0e0ea70b8d9e4d419ea3c40a39ad0e8417027b8527025acd61ada7d5906048ce5c19460aa305b882fcc2f8609d306c2837ac1932219328745e4d61d4662350fc18210c1cc6096306b183a3c3e5e0a3f0fb682e8c17fe1723291a831dceeb20abf162b8343459060aeea91ac22e4bfc962358704950d41a620b31054483a243e1e2632aa1ac38241d4645d50fe6820b42f9e0adf05df87e8c14c60d7f3bea836dceeb26fa1059f5df5611726dd5059f91f56cb4a0b451b6b9db54f32a3d8906c182e0c13a621170b958a08adbab0b453eac82a8c12860a0d3c92517561d4646d504be835f413fe0a830435829ac13a61fd30f69829cc3fe656d4bb6ac2d14834956d585a287ce4672d46d58f9c95d54feaa62d50f5b9dd6456e66614b16add3541a6e775904e7834348f420a4eba6ad4354f1aa2c57206a839daf1ab70d534ac839dc1a8a2de6b86ad03543d7d50d5a06a8c2cc1ced40d585a29c592feab08cf058f832dceeb26fa1044f55d56c2aa0d5f05a299592f6ab0b45330892414cd4a79b906048807c834a706505048274cf30a56a506c182e0c2e5617ab06f58d2f4509e33a71d2a8c25ac2ab09452b2c97294a8095e55b01c99792dcab0a0d122753956d0aa7655a6ca837443f220851197b9115413a6086b06c18f90c14060beb0ff58307417a60a3318f3822cc11e65b94a22ac7b4c3e660b732dca5a1563ea624191609837ac17d61feb04e982f4c14660cb30459823cc1ba21f91042896e56b08a0b80b5cac7e14d3294b9586729e25448320deb0bf58274c3fa617d33cca53656196609b304e9828cc12d656a4bccac32cc11966c94b4cace79c50ce6c9504658332c1596) (ReplayFast.packedGroup 6 0x678386a288d944e657b838fff98a0c192a0a95074a85b3c19be1edf05ef9360c3dea626ca6c1c20042d6e626d067a82d14f6e20a350b658d9a412de083335f087bac2fca0d15160094984194617670f8882c442f8608230f8d8207c2e367e890b6058a0e3ffe4c83046b82c3cde0647aca641d020cb1065483b236833d43dea4189060b5620ee106775905db9a7f2e1070e090f7a9d7f49e0540838b6b8223ca4da6f038f7a93c0eee3a401cbb81c7ffca606088f071782f7c3efe526d24fe87bd483f9530387519440c152a0e950f769940c3dea45030f7e8fdc2ca075efd14215140e62ae0af5051a8caa411963eb707415440e1d466c030bb1837ac13a60bf304359980c14d22900b301da80ccbfa1ef520fe82e0ad4071fff31019dd64f80617b6b101c7bd464c649fcbe01ddd64176e59fcb601c7bf41c4a680330018383c179e49fd3bac82edad0071fff0587820bc93fa47acb001db7f414d20969048087c0419da09ed160a8336415ea0e0b04858274c17a6174b0fb582bac19aa216305a18a9c2dbfb0e0922fe9d7f61a620b3136e2597f6eeb20a36a2fed27f4eeb259fd860b9a7f63d9a58b4a4fec7bd4c8da278f26d282e0a83fb0ea30f7e8f58abdfb0ea304658eba4159576fd849182d32adfb566d072b59bf62e560aab04e9828cc17e60c3311355cbf6141e48fca97ec28841b2162fd875197364c36a0bf30ff98208c184609d30fe985d8cc76a17ab05358d41291fb0e09075187ffc2f9a0b6306ab85d5c121e17cf074f8237c15be09bf05df85efc18fe0a7f0b84832243f460a63214e82cfc82ba0cf53cae822f4faba174d0f9c835fc11a60b450666905f4c2fb655d28da505f6166a0d3530ae836dc2dea1f2d24d687eb4eeda1fc704138389c3e36091b058d83a6c2e36085b04ed8341c198e0dc705938376c3f760b7b07238359c14760ae705438ca04b67a7e3d070a827943fca0d6d0bb79d6f42ff21f450bdc9677452021f99048c82c641a3242ed2208830f4432665ccbadec20041ada0a1f0ba282fbc897a0bf30bf987fcc1016663d04e982f4c3fa608330f6985ecc2e660ab307399b2f417020911065087b442d820b91071099bb4782a0b8cb65ec30041762709cba5ec2e0412220ea10f68512f652021f990574827a41bd2573d0b9582aaca53a09d305198359418662df7104255cf661260c1d2c6e82f74772d5b3d867582bac2dd61eeb04f58274c17a61fd30419828cc3da61f330b9582ecc1566080b04b98878c6126290136bc82fbceeba0bf0bf1ed40f42ede423d05d7998f455662900b31ec2fcc2fe659dd04e982f4c17de0a0b048582964f079423d84d1832e4999a08950652822942fc60949066893982f07b1fc5057499f845f0608113436540f6143e76dd2fee85dbaffbb0861243657f7619720baf31ee8a404bbba16e9057485cac573e0bef04e9836cc1ad670dcb1eed3374b3ba1fc505f75777652021f993f6e87ba4b1ba0c1d1bd582d64573959dd8bf98202c17a6083305d982dac1ce670dcbf6eca4043f321ee90b748f14aedbb735d0bb787e94112a17c52c6e933743f323093048c82fbc164a1f250b9283964d4714cdd85f987fcc13a61fd30bc58292c77c958dd8f698ff941ba548dd848887b42e1bb17b93bae82fc416e20b4d126485f0c1d3a49b4bbaec20041562087105c687b041b861f61063089322e6bb176f0fd294a742f8a0894beaedd5742e6a6d5dac5a935763e2a6eecbaaec3734b16a655d8f8a91576785e256ebcaec373418aa0ad524d687cd457d2776cb0aec7ea465a5415daf2e9b972fcbb08b92152579762f7a0d7eb72ec37343e7209452d2e8234c1afd465d84008318413e15a5da92e836dc3f52725d868694682a4bb619d28da8b52445f249ad062a825b43f8e091b06ed8391c3e5a0ad506bf9da7413a61ed33ece82ebc2ede6b9d0535825ac66661fd3051987fcc13662d4f06e85ae761b060b830401833f411ea52ed193b5f676100239f92c6c82e0417060ca1067e85b0414423276accec35b4136a0b75052e820f41539619d8f8a8ca041bb6091b0fe38b5247d95769d865982fcc10d60dd105e887e641b062d4f04ee899baa53b172b1ff287caa853b1fd53a4e836dc1afe4c9d85de97eb2e93b08b90f7a9ceb4a139449d853987fcc10b23eb30be09c27619e20bf0a84ec25143f7a4fc513799f454126a6d1d358a5dc762e560aab04e9828cc18667994ad8ec234c177a47d4a58ed5474128a1fbd16e593f14f3720935368ec274c77121ed32c8a554761c12741d0bb28239419ca2419170788f9c450a0deb05f585fac3fd60bd104e982f4c3fa60a330599821cc116608ab0479886649caa4c1d048482d2418a26c1d855082fc2983b7aed07045d076aeda4fed27b682dfc16be0dff37f685d343e5a3f81115b98db2803b76b91c278813cced96fed97309adb29fdb67ed23f693db4155d67eda7b6834fa8fdb094515a287ef4501e716d10e78374417a2174d05c8820441bfe0b5f22f687c5416fe59aca2f6d67b4ddda59acacf6c35b413460c2d051687dbc2f5e1fad0fe39d824104d6eed99408376c12361fc71f6559bb6c6320d6ca376c5c0c1aa57aed85c4883dc12216aed8b8182c0c164572ed981282522a5db0cd104c88252285db0d6d2c7683974153a0b0306ea834e4169a0cd10468827c2b1db0d6d04d19fdb42e060b030bf18bda415397f6d851c8de3469420e58a7b6c2ef4a6d9776d92b78f502aedb4d6d3b2a59db62fd61feb0fe9828cc581d6b6d991999694fb4a55c4a9b6c2b34f6a9636d8613895bc12d97d6d973b9beb43e8d6d6d84a28f63a9adb6e6d10cc5d5b610020d6d04ca836542dbe1fdf372a87d7a92db0cd13cc45c5b6bc2a65a535ca585b62ea61f5306729d252bcdb1fff04775b9b62e5609d306599f1b2acdb1fbd3236599b6bfca2512a336c2004114a172514a1838643e420b8ca936d462410ed626d86a28a14a84db5189055b5f1b698da0dd0ae36c283442321f34a636cb2643f2232f6aa36d462414ed)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fd3041987b4c2f66172b0b9987fcc1d667edd0fcc9d2f41802449cbfb9c20041ada597304ca836543fee1f1f052082d041c3a0d1d3eb99d5b4b5721f1515f4895bafae775730f8a87ea4e5a6256ebab9c220c7a825c6d0f8d8369c10f9597386a29a5ce82e60d8f0f978397cbea6617ca0b9c20041ada09a321e987b14138a0dc505e2827dc199e1789047182b8ce7661f15048a82c543f520c551f6587cb415aa1fc704138309c12360b1b0f8d82dec1c8e1ec7043382fec118e0a67042d8361c6d6e1f35389987d841c42092105c682be4712573b3bf19936ccc7670c550f9682b5410da3e77045a536ce8b660d870f8d8309c5d0145b38400835b481661715070a8fb2c18aa1fc704138309c3e5a0ad5048d82c6c3e361f3504038391c17f61f8704638299c10b644b30fb0828841c4209210bda82e3415f20a5d05e1512ce10020d6d04308298418c208f50542820f4489940b38400835b418aa1f2d056a821b43e6a1fc704138246c16360e1b05bd8391c3d8e086704bd87e1c118e17a7389985b0414420e21049085ed4171a0bd9052e8f282e26708010430829841872486cbf19d58cc58ae0e1b048d87f1c5d015633a31985c54d0c14633ad1983454d0c15a3386b683154dfa64fd3055a822d414ba0d5d072e9c0cc12360b5b066d837ec3e8e27130b7c82e3416220d70b819c386cbfa635c53638839d410d95fd3935b82002dfa75bd327e9c3a1c1b0e091b0f8d8386c3eb63de4ade9c35b411063ac5055a82a7440fa087ca1e9c7ce410020d6d044198b4c2eee0c4106a082474163a0c5527699874c3e2a7ed312b75874e11063d413f69c7c6c1b0e0da733d653b4e11064ad30fd49ad643e360da7043e82b54b8d94ad3a6ae9c0e2e5a71f1b042d87d82c5a758d330be824c4191e60d2b669c3334920a66112a6c90e848c0a0b80bc69d5a4ce6c558d3b8698323cbea548d3862a93d4ae1a75f5304989834efea61fa927d05fd4e8b260e36afa9c31549aba4f5384008f50445f21f1b056d8276c1b0e0cc705938a6dc8ca61f2d36c9831842d826d53851097e4a9aa7080105f087f843f020e413f299654e18aa0db50fc382c6c130e36b6b0a9c391c12361786bf29c31541b6a1f87058d87e6c3ec156538666998448e6946538400838842d8216d506308218418aa29b706b68268c3e5a33a924d68932451c2304f18c1829742f6a08f504e48294c1ae249130bf187b94ed115f9386b68268c64863c4119e48c60c109a096d1b3b839743f8e1713054e8246c2fc6083d26f18de32db270d6d14db8cf2415aa6593872e893228b2708010f98822c419620e1705bb9da4c2e9a0c550f9682b54131a3fe107265da4e8eca7b54ab49c2c54a1c566938fff83254152a0e95042b8295c1bee17f70b6785c7c19be1edf05ef830fc1a020881047687bb49e261f1519408376c12361fc72f8983734141a3ecaaf89c5d7c159a4ac2a789d644c2ebe2e73061a8232c19960acb0f658274c17a61fd3051987ccc16e609f30b9987bcc19160ab30525829ac18163ad6ac89de78c2e9a7e12a489c31b43f8e091b06ed834ecc3497e138400835b41346088304b787fd445f2222f062a8f50446de1f2d056a926b43e36086d2e368c60c609e0da70fe38209c12360b1b04f38296c3f0e0ae729f185f8ccfc60b03043e829741cba17b513d18b7f4a5f967e384d18df5c11ea171306688234461ce0948a9f1c35b411060e650b8188284506e37d6a6f1c268c18ca096504a991974675179e3b9b185c541b9a48e3067a85bd412de0cb904d79738c19d616eb04f59288c13a61fd3051982dcc2f560deb0535825cc8e463ee506d28fca2b9c70ca3055185f0c128677a3062a8802413de0ab105748a0a291c73ab705068debaa1c765c334fe9908c4d2e2733067a8202c10660e730f758302419460b710be187cb46751736384009158c3e620cb1070b82ddc2fee7b553e61833d4db420c0ea2b1d708c192a081d042b85b3c110208ed0f7692b0cd1466fa306e69098c94460ca3055185f0c1286174304f79de8c46ca2655105987e6284c70ea30bb1837ac17d617eb0ff58274c17a61fd30519833ac1be60e8b0b85823cc19460aa3115e87c6468a96fa3a95183734e74577a38400833d4445e22f919e487cb4675209713c445ce8e100251a3065182a8c2f8609430ba1827bc141a22f91ea0888bc3e360cc70f968cea4bf227888a8d1c33ac2dd61eeb04f58274c3fa60833051982dcc1496080b04b991c8c2dca0c09050287e62a5470e09075185d8c1bd61feb04e9828cc10e60ceb047982a8c18122fc911b85a28e19260dcd25918208c1b4a0ca30675827ac7e5209d3051982dcc12e6472387048fe241812174911b852c8e1d46081f33119648c589a393d25118328c15460993063c839e42dca2d6105045648e1d46096f0fd287fd47ae64a23065185f0c13261f2d15ca8cea4e2023852b311c37343fea3c40bd11c2004cd126a23b5e285b0294470ceb0f758274c106609f304059c582b84778232a1182a04a9060e56aa11da7f4c8471ecf0f7a89a5af0471fd506e69970cb16a0a691e869730c2fca2c0104278359c16ce08e7048d82c6c1d360c3b059d820ec4e66080b04198313c50520e73055883024882a0b7118e782522cb870e09054087b8413c20b010f849241418121ed1065982acc13a61fd30bd9827cc3fe616eb0fcc8328c1a0a20a90f8c52b0e5ce62852b961c2db46a0952c38704824242f2248dcbe61c7bd4ac295cc38fff831a414d20e69068b825dc159e0bcf0417838bc3e021ecf34a182d147a1a0a1516008359c11ce091b074d830ec10760e09134b89ccc2dea1ff304058a0a43fa60833157282ac415660e730be48302412921fc92cac87b42d2870937068682d147a1a2c0111838313afc870ea30fff87f54ee060da33dc1831a414d20e6906b482b3c179e082f071795e0c126e6783067a8a404101608330f758313c2ea20b451e8689c3446ea0ca3068a94224a4c20d4f0be187c4416227e892d3055e0e3dea) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x603baad6980e280771fd52fed5ff6e13920d70afedc7ffc11a60bbd336d829a41cd2171704bb82ddc2e9e1f4f06e782f3c105e0a2f071782cbc2e5e45db0fd4824dc3dea7a5aa2edc2d14159a1f392b6d882e4b4b63c9716008359c12360b5b134b833d468ce0c4eab6dde34c126d66db8fff9bd6c2f060dd70beb83a3c1b1e0e5f073f87bfc11fe0b4505668944c3d9a0ceb0b75827acb16a09d30fe9828cc3f521ed30559825cc18ee1ef53f2e5bd6e1d46435b056b87c3c2eda0aed0bd18318c168a0acd272d9604411721fb6a1adc2d14159a4e5b3cad822e43dea56fd19198e374b639795b8fff8305c2f6e0bb7055b829dc142e0877071b87b3417ea6d5ca72dc5b449939765b84e18d282acb70ea306d19cb0a8cb716d128c45e96e159a3b16ad2ddf90c109d6a5b8fd28dc8412da1fc707138246c1d360a87044a82c942e4a4eb92f305916efc8609aea22dc2b3462ad785b8fd4839dcd0b70bf5258e5216e1b4a09a50bb182e241c223ad2bfcdd307412120b49360e91152ef370801066882344bb35479b8435831ac14d609d305e987f4c13e6172b0f7987fcc572d5d9b8b609906c12914d9b8fff935743e7e699b0bdb9dd64159a0afeb4cdc7ffc8b5a0afeb8cdc35b4cdda0a9d072a829742f695e9b8fff82bfc9d371fff21959646c3e2a0be5060a82c54a65617b70bde82b543ffe36b707438261c18aa091b058d8386c1bb60afb040387b1c124e0d6704f387e1c118e0ae72f3691c6cda360e1f22958beccad9617eea38dc268c16e20d29237582524171a2b130f64821342f6a4b8b13625b46e8f9609852015836e4129253ab3c8dc5b241719591b8bde9b3ac2e2a0de5040a9dfac15aa0c55045a83a1c130e091b058d8386c17360ddb069d8391c3d8e096706b38279c147608012f369106c2d82641b24b682522c8370a7111895106e3ffe55ab0468825241ac20d49048c822641c3e2fb322958a604134a21f8bbf5c2dc415aa0c55045a83a1c130e091b058d8386c2db60ddb057d8391c1ace09e704cd828ec2d760bfb04638299c13461fff2375949ac1c3e0bb9229585fbc6a26766b0bf182eb43e527661047751bae3ffe0ab13b9582fc41c3e0873073998bae13a608330f6985cac66bd6ceb84d187ffcb65617b73c5a831546d6e0ad507438261c1b0e091b058d87c6c1c360b9b0b6d8376c1a760afb04038391c3d8e092704338359c13360a3b0b5d82fec3f0e08c705338221ce356786b29358387c17725815317e85fbcecd60bad0f94823d411de17030bf187c946a25766b84008252413e20b8d0b9285e041b864a6b857c8af8c1831526b8400835b43de216f10b608252415220b8d045082f2411ba466cbc35c268c3ffe73ab0bf7897dcc5fa0e1f33d585f8ce0560b8d04a487c4c1a263696b3d5c36b4edf947ab85d6821941d520a85066883a62e7570b8d29d5c35b4134609c306e185f8c153a0dad071182d32ab570bad0fa883aa4169a2561043282594164571ab84008268c3ffe0883315585fbc12e20e710b6082524175a0af10fa882d344ac208f507548294caec162ab8fff85ee44bee62fd06dc8387cee5608ef0400835b413461fa504c282a141a460923044c82a742fc616c106fe82c842f69772b840087bc42de216c1053882522b65753cb070d8246c16b6229ea995d2624a96a0ddaa195c3854122a0d1504f287f943e727e2b2a5a8386a8a570ea304d187ffc4bee412b047785f0c10467b8aa095c97dcc3697e2b8fff85ef418aa63cb070f85d142fde09a30fff8dadc4bee0e8704c382b5412360b1b06ed87b1c124e0d6704f387e1c15ce47cb2015960ae1292702b26a585f8ae0570ea30ff197f2c2ec5402b8b7882eb416995fcb8fff83524c42a1faf0bfe826442f6947cb86b68268c1a4609233e7452f2e16e636930fb954f2e785e444ab1e5c20041ada1fff0bfc8becce8961f450bdc95b2c2f6e444b0f8d87bec2ff60d8705dc82ad4116a5bd3072e835741bf20971135b55b2e1c1209a30fff9542cb02a0ad51b5b83a1c130e091b058d8376c3f760b7b072387b1c124e096706b38279c3f0e08c7057395d2c134a684b047782e24cc960a5306a4836b4e5d9574b84008268cea966d4b0bf18270c171a5f91073885b0412920bad057882d32da971fff26a5d2e2c11dd754b86b683a8c1346664b06498294c1b5a0e230bb1823d4153a0b91074e9af34480a0e25050888a143da1664b8400835b4134617e305918270c127a0e8d05c697e442f1a0e710b60912d411e9744b85838326c170e36b6a225c7d6c2fb6498aac25d4b0c1701684b870483a8c13461fff06d28269411de738b04a483524171208f3051987facf71717630ff19ae2e2fc64b8b86d691bb2e717080106b68268c175a0cd105a696ba411ea0af10b8182c0c2d8217e3054e83a44acc1498b8400828c4679e2712b0c5c2ec413620b8105c483464134a34c50fdc85b92cd17080104c283a1412c20e98b545c7ffc88b14a8b875187ffc3fc61f250bb18d2841b4a36730fd7886e410b20b1922085122ed116530b049f9222ad117530b06575222ed6160e4923855422e1ce60bf1047887dc417020b8904f4820942dca080504bc51c2e16be08d30bde9e7cad617430b22ae98c2ca61708d3268558c2e16fe222ea185c2d4c3e2a4d0b05bf946d29a1717bd3c855d42e2dea4e54aa85c5bd4dad9650b84699594a8a1717bd06ff5e42e1346620b0616828b43f9e16df2f059042e10da1f150fd65782e3f8e082706138246c16361f1b07238249c3f0e0d87062a82b54b33a1f34b105d002c192a081d0bfb85b3c1a3e171f046f8377c107e680b30ae9c02ad017222f0fd49c02e3e7216b706a299a4a801779f3063482ddc3e9e0acf30be95fcec2ba4d5d117c8f5043e36085b056d8276c1b0e0cc7059383154100229b70f969194cdb260c6136a987d82f3e70e0907519cbf4fee608c5066282b141b2e0af70f7b8233c163e0b9f062f82c241112617d30ae832dc11720b450b728212c18960a4b07258274c17a6) (ReplayFast.packedGroup 6 0x66e704a183974153a0add071e820f4fdce09c33ef385fe41d0a402b3344836143ef216c105b887b04144276170bf18324c1b5a378d10508246c2fce08bb0bc382e9c193608690bda82d1c1a923ca1047a83564172257e704e985cac2f560deb23f3830742ec64e179c999cb0aec2f0d6705b38246c163608bb0bc382e9c128e086906a48ac4c2f6a1f8d1e50823d41ab20b912bf38274c3da60d330ba591f9c170208d50f9187e8415d616eb05e987f4c9fcf173305599d2f2afcf0b330659923728fcf0e090751920ec16e60af30fb582e2414460ba519425f79e10021fff05dc9079c1a9a53ab044682d9c15f20b1b049085dec2d8208613376823ba83cf0d29232e5fb9e3ffe483b0bf78e6d44bee62fd070f59b9e10021fff241d9739c2fde25f7317e8387ccd1216c13e73c388417195ce784009af14f44616c105dc831843df20b4d0b6482eb410d209491d80822eac1cf080106b687ffc2f860c3d054e83a741cba0d5d052e9f19c2fde0bf935e28a6cc2d9216c127d382524194208610be485ca4b2ce0b1b05b382b9c8f95596787518251c11ea0803393387c8cecce09d30435835ac9ccf242307415d99e90761ed30bd985cac88aa0b81055987f4c89397267a41d833ac2dd609d331935f19e3ffe483b0bdc904ac1c3e486706b38246c2f0e5867840097e9c17194867840091f2c3dce0c9b05c68311cbf4f0e213fed85ed29f4f0ddb041d8246c1d360ce7047391f2ab74f7f8735d3d321c19ea16f524d694c9cddda3d41117c87c6c10b609db06c38331c1b8e0b270fff920ec161a232118c1888bca616236f329387fbc18aa304f04b687cb415aa5527041391d94fb0e0b1b0b66828ec15ce082b0615828ac1c56092b04e982f4c3fa60833071987b4c3e660bb305598202c1ae64847042c87e64c88e091f36bc9a3ec17e208153bae91f2c1a927327a01582522a64f17b9331358c9e3fa60ab3222a5f49e1c12483b04d882ec4b0960b88aa93c361c736d6527862a8a6dc1a6a1f2d24d6839b4609e1fc73f138246c10cd7e27840087cb4a77616c105108388489f56627a41d97f1c4bee24193e1387e3c844e1fd506e69271a844f483b391d5f09e9076403b0bde82fd4ff8e783b06078273c990e650b23b285d343e5a49ad22e3926ecad597fc786e69e42abf8f0ea3241d825f41afa17df0bb682bb413fe08d3201d85ef41d0608bf31da821ac14d60a0d21e98274c3fa6174d0f699bd628b8f328106ed8246c3f8e410aa4e3d20ec141a530b0f77827fc3f1e0aaf069f897dc8916241926ae88dbc45f23d410f8d82b6c1b0e0b2707338e6dcb88e75471827825b47e1e1fc704138246c16361fbb06b3828ec15ce29b7069a9bd1c3fca081521fd5bd1e1ada09a33bcd939842fc67d473d238d2845ed216e5072c82a743e5a0ea518305f51e1ada0e5d054e82c0cf029754786b685f94142a1715160082b4c1ace0b67048d82c6c187617870bbd8a6dc712608013bcd8a6dc6792550738cd5e91e1d4609a3241d830943f8a176306378324c694217e2ae23c212c149609d30fe987b4c4ee5644799558234c907632ab0bde90f4a908f4d0b04ff8e6dc44d636b332e65fe1e1d4617ed073187db417460bff1a298234cc4f60cf531055ae1e90764b1ca5c3c21cc1ce609d3041987b4c66bd7d878704920ec2eca08e5064189064450a0deb05f585fac13a60bd30fe982ccc10e60bf3045985f4c11561f99042c9f21cdaf20bf10be082e041d4217190f688307416921ee93a5e5f21e1c120d31059882fc2990f0e09241d8ad1417a20dd11f078ec3c4832470714ec85cac115609d30fe982ccc10e61f73260e8f20416922876a383c38249076294f3aba932d417e617f304058274c17a608330b99839ccff357507acd6962d2aa0f0e213fed5941e10960a4b04e987f4c3da66ad8a483da2ecf5767607068f82c7c1abe403b044f8a1a491a57607a73d824fc195e08370bc7834fc13fe0bff0f9c94fec1cee46bb3e03c2fd47a821f1b0b8d8371c7142096d0fe38209c12360b1b06ed87eec1c8e086704bd87e1c2f4e080135f087cb412b253bb0b6082884124263bb0618953445c0153fb8b688aadc87f7483b0fea97bec19ca241906f585fac13a61fd305f9822ac141a25f714ec87fbcb02a1f992ebd87bbabdf74d7b067a8f504609e2d3304b687c6c3f8e082707138361c128a091b058d83a6c1ace0a3b057382a1c736e58b5347d87bba89f70d6d19e497e4ccb2568fb856a908f418de1fff0586831542d9a082b0615838ac13a60bd3041987b4c1416172b04858202c14b2783d1f5987e643fde5d7b848f82464d4b54d7b84a2920ec568a0a0d1ea087c6c7c1e0dd106c382e44609e39b73aba91e6c1b0608033c0a539ee11a66a7b06c082b3c80761ecf0ffa95fcad4f7427b0bf6900eccd760abeb13dd20ecccd9427baa3d837b42fbe403b045f87fd491a5547bab5d9e0ec9d765ebb25dd85d7c177a47bb0f9c920ecaf7616b705669916c1122450904b755eee2da21ef51d5b51eee19ea090d0b5b822e4756d4bbba01d8b9848b7553bbbfee82002c777080106b6838841a4260511004536ee1c120ea3241d9216c2dc945bb8f9c926ec121a6be105b7526ee907609b7165b8873c10b60cf517a057aee1d02403b072b53aee1302403b040755aee3faa66bb850694c2a8d770d0d19695eaee18d20b1706bb8233c2d9e092f0f9782abc807609cf0f9c85ef489760d37068694c2a8977483b10e7833d4a61568bb86b695cec2d9e091d058e82abc807609cf044194694c7b23d40ab9ddacec1b020caf201d946d43d9d6b3ba8da9e0ec9c76693b068f8377c107e16b7049f85d7c11a60bbd0f9c82b3490764559322d5a4eedc7608d3201d8395c136e1f3906a28b984c0756e3b91b1839da9c77483b0b68822e4c476093f041b85e3c13fe0d5f391dc7afc3dea685ab11dc234c168a543b201d8395c98772e612ad6962d2a877083f17399116c2ebd783b864a87d7c80760d3ea41dc283c1b9e48fca81dd00ec195d)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd1074385bec2f761f3506dc884e4170950ef840082b6c198e0b8d0710835c2dedf080104d187ffc1a92416f36b785f8c11de4b8b04f382f9c12361f1b333b8371c18c267aab6b7c20041ace0b670bb38246c16361f1b333b8301c3df60c610530836e41709416f875187ffc90761fe3381585d8c188e6215064d87ebc3dce34a0b537c5ee4cd9e512f3717996bc1d4a09e535db83a8c13461fff241d8387cb02a2fb32f368399414ca17e30ff185d8c104673af269782524123617db055d837ec19ce1f1b35e29d96c183229b2b9d7d20ec1a92674f14c0887e4198e1f71068c87c6c2dce4a8ab2d7d60bcbcda4aaf073899d3c3e8e0cc7056385b1c12361f1b064d83a6c15f60e3b04dd87fec1772641b15f1830641bf14aaf8400835b41346088326978246c2f360e870fa383a9c19ce59f70f9a821f41c7a6b2f04a482f6c3fb60b1b064d85dec1bce0a7b25c585f8cecb65f91072c87d8410c22f8eb597c2eb419a208f504a385d1c16360e9b043d833ec78c14d2f86b685b6c1bb60e470f638249c12920a9d05d682c0cc96d512f8fff83a74ec5e0e1f27179b8be3dca6dcea717daedcb05d762fa41d960545f66650735e699bf4183a0b1906118fee43f320bf30bf98274c17a60a0b05858242c14b21eb927ac936eab05f174527e799d3c3e8e16c7048d83a6c1c3608070ffd9e88a9f9f73cf334496f3ccf9f091b06ed87b1ce64d5bcf8bcd837ecd78a1f60b9e7c301c1c0e0b1b074d82f6c2f8e7326b6e7c268c3e4a17250bf1836b4ad9e0d5306f382f9c2fce0b1b0f8d8326c17b609db06e382d1c1292402b325b55b3e3ffe550eb367c35b41ace0b670bb38239c12360b1b0f8d83a6c1bf60e870fa387b6c128e09c70b8d87bec10761f3533a782524175a402b05a682ee4c96e0b712cfb91bac1aba09f90ff2837e2ce9f0e7105c651d3e1c121fff0441920ec1286650f070a827943fca444f0bdc823e41b8609c3305b85d141ace0b6704738387c12360b1b074d8becc18760e870753967dc3db6094704e3820ec3e6a087d325b82b74175a094906a4999dc57c60bc905c4832843f5e081104d2910447209444f8fff920ec2fde25f725e598bf41c3e5f8f048d8359ccd1d5f8f84008268c1106483b0bcd8316c1d0e178707539083c3e6a702b0b8985b0c2f6a087d051082b743ec20d9106508356444263113148082fcc2fe61ff304e982f4c3fa61ed3058585ccc156622bd3e9385de2cd1f0d6d04d18376c3d8e09272015825241a927d0f054e91c3c99d20ea304d187ffc90761fe3381585c4c2ec6084706238291cc42a1f1b064d83a6c3f5e1ebb049d835ec1322641b144951c3e1ada09a3241d820f41a061f350bf18261c7d82702abe87c268c3ffe16c3387b85f8caa1f170304775943e1ada09a30fff920ecb4ee17ef12fb98bf41c3e6bb7260787c4c841e091b06dd82bec100e0d6704f399a2487ae17e306d692e2c6272378ca107c35b41d0e0c671c4987cd2981f7ff706b382d9c11ce091b058d83a6c180e09c7041d99a248056667704a45ffde1ada09a328fb9f7dc143a0e5d0b6187cd42fc60e870b818246c1b760afb0403836e4cd157df786b6967dc12360afb04038249c13ce43d7069e82a72b3ef0d6d044183a1c1d4e7bb6a8fbc20041ada09a30441920ece1ee4b77347b8246c2f360e8707538319c3e6a087d05e1838f4e05617133f7385ed43e360a210bed85cec3ec20949063082184f31168f78f63900aceeed70f786b68268c1cba16c30f9a85f8c1d0e0dad11495ddde1346483b06ed8391c1292457738159d3a296ef0d6d0bc387e1c108e091b058d87c6c124e09873f7382a741c7a1f34a2bbc20041ada0b4d047a83184ccee091b072d82bec100e092704f382b4487ae0c99054e599de2f360c3b320d87d82b4ef09a30fff8370c138673b70f729aedc98ee17e30732823ba98ef0d6d04418359c16ce176704738246c16361f1b074d830ec15760dfb074383a9c3db6094704e387bec10767cb73ddbc7cd4107a087cb5dbc7ffc3f4a08eeb9dbc20041ada0883305b8359c16ce17670fb38239c12360b1b0f8d8326c1d360c3b055d837ec1d0e0ea70f6d85dec180e094704e385c6c3df60a7b041d87cd410fa083d071e962dcf96e668920159766af96f0bb9325b82eb412920e71320d929aac96f08f505a687ca48cb958b78fff82054164a0e59051c823bac16f080106b68268c2fc60dad389b82a74e32e0d0304f38379c17ce17e7048d82c6c3e360c9b061d8346c17b60dc706ad82d1c169a08f5063087ca415a209490b929de6ae26f088304938349c12360b1b074383a9c1bce1f351050821f2cc6f0d6d04d18220c17ca0c15048a82c54ddae0927069382c9c2e4e1f27048d82c6c3e360c9b074d822ec1bf60e870fa383a9c19ce0c0704a38271c1bce176704fd82a6c3e6a55d7072e821f4187a083d071e90f5c13866fa90bf150f5e3ffe483b0bf7836e48a560e85070f5575e1ada09a304419e46ccdce0869061e85ca41652087d047a8297414a63fc8b76bc268c3ffe483b274b87c6c2fb60cbb063d87dec108e0d470bb385b9c17ce78572cab9e35c2fde25f722958387cd72e582abc6bc35b4f4ae7d573c8d821a42e520d29047a82d343d8e09c70be38246c16360e9b06fd83a1c1a3616fb07039e88c3e6a0bb9041e8eacafaaf1f470b638246c1d360e1b057d8201c3d8e1ffb2e735655e13461fff241d91f2c1c3e452b0bf79d15cf4ae08f506d685f8cecb60e59049c823baf4af0801043082ca4129216c905c687d1c2d8e091b074d8386c3ff66a22ba2bc35b413460a53049e8a692f0af1fff04a197e5c2f8647cb0f918387c19d662eb0f7557e5e3ffe483b38cb85fbc4bee452b070f9b65c10d26b978694900ac138e17c7058d83a6c2df60e0711e45b65e1ada09a3241d87b24e05617b50bf182d741b5a29a1054e5c65e1ada09a306e18270c153a17e306d68a6829d2f080106b683a8c1346483b0b8d82b6c13b61efb0bfd8281c1b0e0cc706e387cd4c1ce) (ReplayFast.packedGroup 6 0xd9f2f4d651063ffe099f0686832db88830d0d050bba103f0830ea3241d8322c17d675acf420c24dc2d6e0c17051b831dc3f6edf80e820e560418ed90418fffa01057f0208d3057f601063ffe0d45057f6fe0690765e9aefc0f6e042e7ecf810ffa9222b9f030a0d534087f1c12360e1b162b82edc128a4c870b7a9f61c9a160b7eedc0eae04193e66bb05af6ae07cd020bf5241db5604128add810b68b0e045cc24d9ae1c0cf5043e36085b165b930ebbb0309b70fd4ad6045cc267617d408f1048b75b58197309d41bab03094564c0656062da2f500f2c0c3824907665072e6c8c3bc2fe6080b05e9820cc1916508ae4c0d20edf50217bd34b96c60610021fff0f8f85b7c13be0a4105a0bda043d6e2b730fd49ad643e360d8706d399853ed0316d105fa9f6e4eb728680f340c234d4901a68184d1830b4821586818f8a895bbf50317ff069f837fc9076e2810fd4839dc117292810f5f87bd4f0b592818feabd403c503bc810fea87ce4e4ba094572406f2063e72a48156409089c1cedac818b68ad204548256d13e036d2065cc258b504a2956b3c9036ba7073b6920690760b530bb28239419ca24191142837ac2fd609d30fe982fcc2fa608ab06ff85ffc1a7e8f01578087ea453b256d124838faccb369af01873b8a5dc99698f01867aa5c043f529b01073b65c070e020e770f7abd4043d7d8701ab688acccfeb26be10f7766c0653b2483b5a80985b396031fff0f8b830bc1a5e08af418082abc80760dcd04e760c0617ea0aaf201d94c2c139d9d018fea87bd4d70dad0184a29321b9a031f7311b98becbea0309452dd36d406ea167d86ea80c31543e699501a41d8901442f20d6504d28369479f1b90185d68e9c3b203483b0b689d42d2201a90184d18344c3f267f5ef880c7ffc3e7e403b057f6440613461fff241d82bfc11a617bd328593a6c15aa0c552baf85f94142a0d150b8a87c54d0fe0d4926bf85fe550021f9306919fd7c16260d1349008246c19b617870fa399d3cb0cd92018400835b41c360afb04038249c153af801063082984150a0db9073899d3c118e16c7058d83a6c130e1ffb1a0c87cd3f00308010b608c39cc8361f1b071d6a00610020d6d07518268c90765eff2eff8246c1c360807049399a242d82641b051d838ec16361f1b04c38c39c3e6a0943072e8344c153a7f5f056e8324c8a7d5dff84008268c19b617870fa3999dc18c26689070383a6c2f8e67ab3faf82c4c1a26582f2c3357bfe10020ea304d18368c3fc67f5f04298314cb9fe091b333b82184cd1208f5050387c6c1a8d5cff8400835b411060e1b04038391c3d8e6689047a82d342d820b9105b887b041442641b051d838ec12760b1b0f8d8326c130e09a718738311c3f4e1f35072e85ed410fa3ca1056e83564f47d4d7f870483a8c13461fff241d8387cb02a2fb3328398bf4171217ef3b1787dc4134a0e7105b6887e42dca0d193d8f9e1fc2f8608230bb187f8c1c4a7f5f0fd78214c18a62be3061d8246c2db60e470f63992daf0ff0ea3241d93c7ad0ff1fff241d9fafc1c3e5815317e979b42fde762f074e99efc2f86519eb3dfc20041ada08832697931dc12360e870753967dc3e6a087d071e9acbc12920bdb0bed82c6c3e361edb0bbd8271c164e465d337694eac10c25bcebf5fc20041ada0ea304d18220c907617f9221f8246c2f360e870bc387d1c1d4e1fe70f9a908fce79e66890fb087b0414420e2105c68250c1cba0d132cfb821f42da60add071e8324c18a60d8505b885bc412920bdb0fed82c6c1936095b0bbd8251c14f608f505c882b44147217b5072c833f41ab2593f229fcd7244a661762ac9fc3824f47e0909049294a74183a763f04e9832cc10363e410f685d8fe907617ab0fb59e6b4acb57a3fa41d95f9c13a6172b0bd591f9c9c2e0c1ca11fc268c2f861f9306919fd7c3fc60b1306899a0fa887f1fff06ed834ecf33d683f84008220c18b60cdb06fd83a1c2f0e1f4707539619c3e6a17b5074685ee4d78a5bcf043e820442f1a0d910650821841d3a0d5938ef82c6c17b609490be49d99ce4ce09d30f91835ac158571df870483a8c907609472cb3823d412120803356f828a4174a1ed10bb18f2c419656adf8704920ece9be0d250b7288a1410961ed104e9838a47fc574dfa41d8262c1b160b8b04e982f4c3fa60b2b1ff1831ac15d6176b29d65fd7e134608830b6985f8c58521fe6abafc35b413461fff0441998dccfde17c32e4f9467c12460d233e2f87f943dca7e5f048d8336c1d0e17870fa383a9c3e6a087d072e82974bb3e1f252c335f97e100209a306ed834ec1b760afb04038359c129217e305d685bc43e4a0ea906dc821848f557c5f8400835b41346491f3bcf8246c1c360ddb069d8249c1ace0949054e85f8c175a08650b7885b0c1d5220c105c65de7e1ada09a30fff8220c1d0e0ea7067387cd410fa0e5d052e8224c6c525d9f8bf182d9c11ce0b1b074d82cec1076799f84a482eb42de20ea90668823baa33f0d6d0fff8220c90760e1f2095979b4ec5e0e9d254f8246c1d0e0ea71ee787cd2953f0ddb07238259c12926aed05d68c092b93f0ea30fff920ec1a92581f368f8387cb02a2fb320958a604ec5e1f7104d282db443720d193d8f93c7e3e460d430fce85d8c6ce62900bd8fc33ac15d616eb1a2e8274c17a61fd3220882fa43da64fe6b68fc35b41346092306919b87c923e674f06e18270c5e31491f8fa38331c12361f1b04938359c2dce47cab70fc35b43ffe08830bf7897dcd83e091b066d83a1c2f0e1f47075387cd410fa0e5d052e9619ad83f0d6d04d18249c1ace0a9d0bf185b0c82dd581f875187ffc90761725045285fbc3f5e25f7310a82ba42ec629010ba18da82cfdf09a30fff920ec8e9e6a6f0bf7897dcc5fa0e1f35db9bbbc3fca49ef055283724171a1f4704778246c1ace09e735c5527bee79e668933e7820042f361f473e7387d82dddf080106b69bdbce79e50ef0f8d85f6c2e76094905d6900ac2de21ec704e382f1c1d52091b058d8326c10c2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86110fcc85fcc3fe6080b1ca482f4c3fa6083305b58292c14d61eeb0b72bd58416e2d611054e83a74183af6110bb18304c1c261f230b6e83a0bec230ea306d19a6d3ac230d6d0f6a8348c1b0a0e3d6a80618461d46091957f08274c3da617b304f987dadd8222901740885b9418960a4b072582f4c3fa6083305b585bac1cd6aa60f608c35b42fe61ff3040582f4c3fa6083305b58292c14d61eeb7ab0a498416e20e9d120b83613d0230e0904d1920ec5202856105b8836841b0a0cf105c087c6412460c2905f4827742fc61fe31ff16bf861ada0ea3241d836cc17e6084b0435835ac19d629010b72a49841d3a24690fce82e74153a1f2307418348c15260d850bb182dc4124a35f8e1f0c3a941acab9e0fef0c3a8c1bd60beb04e982f4c17e6086b06b5833ac11d61f991480a498416da1f9d15de8e08c3e45b9e18704835b41d46483b6d70824658dc209d306d982fcc10d60d6b06758206c52029261074e891a43f3a0b9d054e87c8c1a46099306c285d8c16e20913168b82fc38dc31ed30bd9ba385c9c20bf0ed70c3a8c3f320bf30ff98202c13a61fd3041987b4c2f66178b04d58292c14d61eeb74708a50417e217a5067882e84172609930fee83a0c68221f22f270c382410520da10678613861ce60833040587e6592c22900f470c7ffc1562e7610fcc8a404fdba0919067485f0411de1faf05c082c942e32089505fc8307552028b6106c28274c2de20db3243282523cec30bf304e9835b43ffe08ef45b098ed415ba0a9d052a8370c17198b618704835b41d46483b05b683a74153a0c990691836142de2094906a482e24174a1fb53b1f85d8beac30e09241d85b950ac2080b0419839cdd2c185618704920ec3f32290164b0ba58617e20ab161d0725861d4608730639829cc12e609d305e987f4c14661f6b05b5829ac13d6aa60cf30c3a8c16e617730fb98b6145f6609d305e987f4c17e6086b06b5833ac11d617d3045587e646126aa61c93082db43f3a0b9d0f918e08c1d05926187518307417ba09dd273387c8bf8c30e15068a827949076c7a10b9587cac11560cab05558274c17a61fd30419828cc10e616f305f98222c10960ceb047587dcc3e160c330fcc8a4059f422e6f04f482e041b42171905f8821e41cf216e51c019c6d39f431fff0bf785d141c3e66fd1b59a6684f36a17e8e3d0c7ffda34217ef0ba28387d9a025815328392e1d33420bf10558838249076dda10b72b0e862e920b890be48a9241291dda1870483a8c13461fff241d83694134a1763047782e243fc60d490bf1825242f5a0d510b818f24b33430e09241d82dc43ee20b8906a4ae4041291d1a18bdc87d142ff2dea104e982c2c457a3949555077a8610e60bf30425833ac61261f9914808374c1bd20bd3060e87ecc17ba17190f91839e418f20bf114a0833c355430e09241d87b4c1a6617b305b985e2c13560deb184985fcc3fe6080b05e987f4c10660c8b0525839cc3dd6fb2106b2a528771420a2905c4826c417e20aa106786e287be420e090751920ec17e20bb104d882e0417120ba50bb1be1042e86325306f487c8c682e1fa0ef90c3a8c90760df11a5e8d8cc16f20979067885e94183a50e9192982e8417261fdcfd90c38243ffe483b0b7287f14104a1faf05c485f2412921711061885d4411dda3218bdeb7485e442174d7090be883ba43483b05cb8315c17ae0e573236833d41b9a43d2ea90c3734c2ba80c0f290d20eccd25a5218b67b2c038a430dcd6dc0614861ada09a30fff82df42efa1f7d0fbf832fc15aa1f2d12019854c16e99121abf9a0303c2430d6d04d187ffc18860a430721833fcfada16bef710fc4056782546d0f7aa6703ec4308376310b2c043f1e0dff05bfbc8838c430e09241d9aa43f443b1816fc06e8863ffe1f3f0faf832fc2e7e0c0f0b5fbb703e4431fff241daa704d8c2565945e0bbf0419fe09df057f85edde202403b366992414cc227cd93dd6823bc1c3e80c10fd28b15c1a360a9b058d83a6c180e1f275810baf04d66a17450bf76c08690760b7316c28274ce5b20d6b067582a8c19462a4d4fe0c7e741585efc186b68268d0f82089d05218390c2ffe0a77201d85afc3d9acbc0c3e0ecf043faa1ecd58c0b6e03378309d778e07af0690765349184972f06f8c280c0c5e0c2aac7a0254d8d9e0eb7043ebe0cbf064f85cfc139e0e5776e0822e4136e1fa934fe7b7063d9adb80d6e0d196df382426d060b949b4176e0bf50f66962d43e72483b26cd7e70611721ef53236a670690764b9538b66a7069076094523b29321be38308010fff87d04118216e105f085f84189209170bcb8335c3dae17d70feb87e041c8296c146608373412ad96c18f9cacb0419ea8cc104aba6b05ba81bac1f2c08bf9cc3159ac1d56087ea49aa5aac1f9608285ca4c2ccc0f960c5b44e071b2c1c6608255c141a483b7a60b7304a4c20c3710e78285bb983483b061b8873c142eccc1ea6082a5b1983403b061b7d3063f52ad01050b75306157223c6ca60c28dd8882615cd260c2b55148230171600892f4138dd8c1c860ac305cd01e8c18fff87dfc19fe0dbf53a087cfb6183087f04bfb7e0321831fff06cf8217c12bed240c060c35b413461fff53a08290c1c861ee30feb82e3c19fe1ff531d987c54ef5a256ed3a0c7ffc1bea9b410bcb87bdc8916099ecda0c3a8c3ffedd410bf687fb41cc60dd70beb83a3c1b1e0e5f047f87ce4a36a1fa96820775063ffe8d410f6b8323c8916177ec6a0c7ffc9076ce4104698339415ca241906f58274c17e6c94105cb87e5c13eed24106cf72507fc821f8f48a0829a41cd20d98c8a0c24fd02820c370bc7bea03028316e122457f9063ffe08d7066b82c3c2e1e082f5e20739063e720801432085d042dc209170b8b8295db8820c36c320c7ffd4482aa41058785c3c105efc40d520d122ca6161f8ec520c2b544cfa2641180b749062dee1f4f0b8fb7e0344831fff070b9122c11adfc4186cfaf1063dbe9040ee20c2004168a8c4105f087f84b2a58c418fff920edbf02) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x246f04e987f4c1066174d0f6987fcc1d664cb5067a9002b26e308b9126278dc774e2174d5290ab5c414920a5704ebbc7042f7a0c36d6b8c7ffd62e20849070b85fdc2e1e0c8f06c7ba5c43faa1f8f046982d143e7217bd58e87a5c6181e1fbd7d589196c11720e36d8b8c7ffdcce2c1710bc1ad1c411fdc1718fffab9c42efe1edf0f9cbeac42f7a0afed738e09c56ce2e8710f9cb26c36ce31f3943d8af4c42ffde671873e82f7c3dfe1f392285beac374e3dc71553882f7c3dfea870d538e948564e217f706c7aa1c364e31fff5138823fc3dbea870d138ff1c42faed470c138c30fd68e1fc71da3885e0da8e1dc718fff85b841c2e0b17046b85b5c17aeb4718f9ca1ec3a8e31fff54388295c2fee16cf066f87b7c17be0c3f0f9ca66c3d0e31f3960d86a1c63e72cb015038b81c41cfa1ed70647b26c3c0e3c0717d58681c610fed7b0e038ffec42f7a1f8effd8d142c3ffef7b1066b82bfc11a6403b05a2a9343ef6317bd061ba3cc3af631fff0fab8343c1b7e097f43d8ecec416ae0e0f05e78337c2dbe1fbf073fbeac43f7aecd0d9d8f0ec41b020a2f05978c5ddf561c3b18751b16c42fda0e6306eb83a3c1cbe0a3f5ad882afc80760bfedad8c7f541b9a95816220b5485d081c5b1ccd883a0415aefab10bde820db3363b1b106f687c3d9363f1b15e98827fbe363403b04ff6c6c70362a1b160d887ef50d61a1b184c0b06c63f7afab0c0d8e3ac41302fab104a28a7642e5609d304399f21b1d6396b1064a834fc11a6e9d0cb58f1ac45cc22453629071ac7f56286b1e658824fbf563cd315698a2ac412620e1705bbb32c43f1d8ab1f158825dc1c5e503b5e98832bbc563fcb10b6b8223d99620dfefe58c7ffd196208d7058787ffc15feccb186a2bb4c31963e8b105ab8383c2dbe097f05dba62c42e9ab3c10fea82dfc11a6dc30cc58f3cc5bf01e8b18704920edbe620d31059882fdc131e178f046993aedfe620a0d2cb97fcc69076174d36e277cc7266297317b98900ed1e61cf3185faa74031e630b5f7d407dcc7bc62fa21551885ffb2e630e09241d87b8413c20bd732368305c19ea1ef5072b87b44196609d306f5890649a160836c998c5d35ba62646d060b87bd4106ebd318469a4b43ba63be310feabb883da6308d379e86b4c62da2f530e698c29242e2e9bc0fa98d20ed6c6208d30672890641bd609d305f987e3da2620caf3bac85d3597a2178f041b82d7c16fefa80e898c7ffc15fe2733041b837fddc62de315f18c2f357441de31ec60838fdf441ee318b7b82fdc1c1e098f64688203b6c631fff6d18824c41c1e0b0f5d188203c1a1aec30dd18d00ed4fa1da31f9188385c16eeca30d518c2d15e7a1ca3184a2bcf443f1df23184d187ffd046209e30fbf82514181a8c30c118e70c5b862403b05bf770c725a20b7ece18eb0c5d863094546186b0c617ea0e0d7880630c78862983104bb87d3c1c5e503b4968bef4388630c8105cb85b5df7a2403b4968660c710620bf70f8fbcf45f7a188318fffb7f442e9af6213baca2f45e7a216f705878223c131ed520efe8c7ffdcfa216f705878223c131e178f201da2f45298280c0f3e8fcf454fa3178f529082d7df7a31fff057f820dc127e0caf0f66bea0397a31fff057f62f469d76f3d18fffa6744192a17f70b8f8337c3dbe0bdf061fb67442da21fa95ce887f54181a0acd241d8eae4c8b67b710448a17446cd25260c2e8c25bc75726be0dce8f23442ebdd9d1f29085adb33a3403b64e87a7463fee1fdf49687274763a20d0f043fa4b4363a308010fff920ededa208b1065887e242e1e0a8f05c78303cfea61fa9068687b354981f6d1eb68832fd25a1d6d18751920edd5a2661124828ce5ca9b2565926309f564b931ead18fff85d35e5a21f7f49687cb47c242fa210ffaa148325a31fff05a2b334416ae0bcf0b6f836fc3f7e097f7668c5cfc179adf80e668c7ffd49a20bed056b87e7c2dfe5fc70bbf693463ffe88d10fa782b3c105e172f0f6787fd41b9a9120e468c3435aa4188d18fffa8c8419fe08d706cf8277c3e7e1fff241d85ef4d9a6f2213dd6ba3053cc285910bdb9aa2c16c22c57070d8346c2e36089b054d8246c16361f1b064d83a6c16b60c3b06fd8241c2e0e1edb059d82eec2ef60c0704e38379c2fb6176704fd87c9c9312fc614dc88387d74a217ef5cc885cac3e5609d305e9836cc10e60bf30425835ac19d61fb30fcc8a4055ca216e56f2882fc41b420cf10be4825241ce22a48ef28c38242f82174904386b9461c120ea306b2b938417e217c1043882424a53a0da304c9a7f043e45ba518704920ec2f720db940288359548a2dea104e987b4c1a6617b3058585e2c13560deb184988af42fe61ff3040582f4c3fa6083306458292c1ce61eeb4a50691463ffe172b0f958274c17a6087305f9833ac3f661f99148082465c9c208ef30b082fc42f860e790f91601463ffec7910b958274c17e6084b067587e64520216e5048c831e411de61610be187c8b8f23dea104e982c2c1c1a22bd555066e461c12483b0bfc9941c1772d3911877aeb03a7230e090fff920ec2fdeb9910b9582aaccdfa09d30519821cc2de60bf30619ac2443f3229011b5982694140a6bad0bf461646990e0cf56c806e6461c120ea304d187ffc90760b610bb08b15c1c360d1b0b8d8226c1536091b058d87c6c19360e9b05ad830ec15760dfb048385c1c1d0e1f47067387b6c16760bbb0bbd8301c138e0de70bed85d9c13f61f2724c4bf184d5168b110bfc96054ca0e4b8705dcac2441d4a09a506d2a668417121763047782fc41a920eb10ff182ac4129295010bf1835443f5e0b25044a82be410a63db304ec8e5241861b0918704835b413461fff241d85b942f8a08ef6d888225533420bf1055885d246a261ef905c485f8d52020dc30be48314c153a09f10f6a82d33b62309a30732829942fc6434d04a462c4613461fff070fa1385fbc2c3e14a8887b942fca08650632825242fc60e7104e182fe456320bc91e89837641831951186b683a8c9076) (ReplayFast.packedGroup 2 0xfffa33c418d2171705bb85d3c105e0e2f0b97ad1c319e30e090fffae3c412620a89048b835dc161e088f04c7ad1c371e30e09075187ffdc6e208c505628365c2f2e1ef704678347c163e0a9f04cf85e7c14beef71044f900ec1abdef718fea87ce41abe08d30bde835154ee20cb74a20b54834ee3937104258292c1c96))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 110 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 110 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed33Bank.Shared0.bankLink m sz extraU0 extraU1)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 110 ||| pos 124)) (b1 : f 1 = true) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b23 : f 23 = false) (b32 : f 32 = true) (b38 : f 38 = false) (b43 : f 43 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b76 : f 76 = false) (b77 : f 77 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b110 : f 110 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 8, 25, 32, 41, 46, 65, 76, 86, 99, 113, 152, 155, 168, 193, 205, 207, 213, 215, 220, 248] := by
    by_contra hno
    have : (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| pos 23 ||| neg 32 ||| pos 38 ||| pos 43 ||| neg 49 ||| neg 56 ||| pos 76 ||| neg 77 ||| pos 84 ||| neg 96 ||| neg 102 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 110 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 8 ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 41 ||| 2 ^ 46 ||| 2 ^ 65 ||| 2 ^ 76 ||| 2 ^ 86 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 152 ||| 2 ^ 155 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 215 ||| 2 ^ 220 ||| 2 ^ 248).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h46 : (2 ^ 46 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h220 : (2 ^ 220 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h8, h25, h32, h41, h46, h65, h76, h86, h99, h113, h152, h155, h168, h193, h205, h207, h213, h215, h220, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 46/2=23 by decide, show 46%2=0 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek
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
  have b23 : CertH5.Sinz.extAssign p w 23 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, true, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact Packed33Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b1 b4 b12 b16 b20 b23 b32 b38 b43 b49 b56 b76 b77 b84 b96 b102 b103 b106 b107 b110 b124


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 :=
  (Packed33Bank.R0.main Packed33Bank.L0Proof Packed33Bank.L1Proof)
