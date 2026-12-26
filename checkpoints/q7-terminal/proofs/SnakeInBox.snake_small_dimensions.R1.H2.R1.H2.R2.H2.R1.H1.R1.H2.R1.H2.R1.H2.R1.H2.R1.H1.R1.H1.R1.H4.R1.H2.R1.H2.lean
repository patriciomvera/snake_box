import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 5000000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 5000000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 5000000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 5000000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 5000000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 5000000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 5000000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 5000000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 5000000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 5000000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 5000000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 5000000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 5000000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 5000000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 5000000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 5000000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 5000000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 5000000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 5000000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 5000000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 5000000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 5000000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 5000000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 5000000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 5000000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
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
          apply (h.2 i j).mp
          unfold Wedge.Glued.near at edge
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
set_option maxHeartbeats 5000000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Wedge.Glued

end
section
namespace Wedge.Glued
open  Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
variable {p : Path} {x y z m i j : Nat}
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
theorem chooseC (h : Labels f idx p m) (hm : 0 < m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i < m) (hj : j < m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i < m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
def ind (n x i : Nat) := n + 128*i + x
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Wedge.Glued

end
section
namespace Wedge
open Wedge

set_option maxHeartbeats 2000000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 2000000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Wedge

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 3000000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 3000000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 3000000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 3000000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 3000000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 3000000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 3000000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 3000000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 3000000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 3000000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 3000000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Wedge.Slack

end
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 2000000 in
def miss (w : List Nat) (x : Nat) := ((List.range x).filter fun y => !w.contains y).length
set_option maxHeartbeats 2000000 in
def hole (x : Nat) := 345+x
set_option maxHeartbeats 2000000 in
def threshold (x j : Nat) := 408+18*x+j
set_option maxHeartbeats 2000000 in
noncomputable def counter (w : List Nat) (f : Assignment) (n : Nat) : Bool :=
  if n ≤ 344 then f n else if n ≤ 408 then !(w.contains (n-345))
  else decide ((n-409)%18+1 ≤ miss w ((n-409)/18))
set_option maxHeartbeats 2000000 in
theorem step (w : List Nat) (x : Nat) :
    miss w (x+1) = miss w x + if x ∈ w then 0 else 1 := by
  unfold miss
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
variable {f : Assignment} {w : List Nat}
set_option maxHeartbeats 2000000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (hole x) = true ↔ x ∉ w)
  value : ∀ x j, x≤64 → 1≤j → j≤18 → (f (threshold x j) = true ↔ j ≤ miss w x)
set_option maxHeartbeats 2000000 in
theorem counterOK (w : List Nat) (f : Assignment) : Counts (counter w f) w := by
  constructor
  · intro x hx
    rw [counter,if_neg (by unfold hole;omega),if_pos (by unfold hole;omega)]
    simp [hole]
  intro x j _ h l
  unfold counter threshold
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
      show (408+18*x+j-409)%18+1=j by omega,show (408+18*x+j-409)/18=x by omega]
set_option maxHeartbeats 2000000 in
theorem stayC (h : Counts f w) (x j : Nat) (hx : x < 64) (ok : 1≤j ∧ j≤18) :
    Valid f (neg (threshold x j) ||| pos (threshold (x+1) j)) := by
  by_cases b : f (threshold x j)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) ok.1 ok.2] at b
    rw [h.value _ _ (by omega) ok.1 ok.2]
    rw [step];omega
  exact left (negOk b)
set_option maxHeartbeats 2000000 in
theorem firstC (h : Counts f w) (x : Nat) (hx : x<64) :
    Valid f (neg (hole x) ||| pos (threshold (x+1) 1)) := by
  by_cases a : f (hole x)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) (by decide) (by decide),step,if_neg ((h.empty _ hx).mp a)]
    omega
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem incC (h : Counts f w) (x j : Nat) (ok : x<64 ∧ 2≤j ∧ j≤18) :
    Valid f (neg (hole x) ||| (neg (threshold x (j-1)) ||| pos (threshold (x+1) j))) := by
  by_cases a : f (hole x)
  · apply right
    by_cases b : f (threshold x (j-1))
    · apply right; apply posOk
      obtain ⟨hx,l,u⟩ := ok
      rw [h.value _ _ (by omega) (by omega) (by omega)] at b
      rw [h.value _ _ (by omega) (by omega) u,step,if_neg ((h.empty _ hx).mp a)]
      omega
    exact left (negOk b)
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem capC {p : Path} {d} (s : Sheet p 5 w d) (h : Counts f w) :
    Valid f (neg (threshold 64 18)) := by
  apply negOk
  rw [ne_eq,h.value _ _ (by decide) (by decide) (by decide)]
  have b : miss w 64 = 12+5 := s.capacity.1
  omega

end Wedge.Glued

end
section
namespace CertFive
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
end CertFive

namespace CertFive
open Wedge
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,12,48]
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

abbrev columns := Wedge.Slack.side
abbrev mult := Wedge.Slack.mult ports
def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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

end CertFive

open Wedge
namespace Q7.FiveReach
open  CertFive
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
structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t d
  num : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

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
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  have a := h.num
  exact if_neg (Ne.symm a)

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
theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertFive.near at edge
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

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,CertFive.near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold CertFive.near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    assign p (endpoint (project x) (sheet x)) = true ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
open scoped Classical
noncomputable def start (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else decide (n-281 ∈ d)
noncomputable def middle (p : Path) (d t : List Nat) (n : Nat) : Bool :=
  if n ≤ 1578 then Wedge.Glued.counter t (start p d) n else Wedge.Glued.phase p (n-1578)
noncomputable def total (t : List Nat) (p : Path) (d : List Nat) :=
  Wedge.Glued.extend p (middle p d t) 1706
variable {p : Path} {d t : List Nat}
theorem small (n : Nat) (b : n ≤ 1578) :
    total t p d n = Wedge.Glued.counter t (start p d) n := by
  unfold total Wedge.Glued.extend
  rw [if_pos (by omega),middle,if_pos b]
theorem beforeF {x : Nat} (b : x ≤ 280) : total t p d x = assign p x := by
  rw [small _ (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos b]
theorem counters : Wedge.Glued.Counts (total t p d) t := by
  constructor
  · intro x hx
    rw [small _ (by unfold Wedge.Glued.hole;omega)]
    exact (Wedge.Glued.counterOK _ _).empty _ hx
  intro x j hx hj jl
  rw [small _ (by unfold Wedge.Glued.threshold;omega)]
  exact (Wedge.Glued.counterOK _ _).value _ _ hx hj jl
theorem basePhysical (x : Nat) (b : Wedge.Glued.inside x) : middle p d t x = Wedge.Glued.assign p x := by
  unfold Wedge.Glued.inside at b
  rw [middle,if_pos (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos (by omega)]
  unfold assign Wedge.Glued.assign
  simp only [decide_eq_decide,if_pos b.2] <;> rfl
theorem labels : Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 1706) p 3 ∧
    Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 2090) p 5 :=
  (Wedge.Glued.extendLabels (n:=1706) (by decide) (basePhysical (p:=p) (d:=d) (t:=t))).2

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def D (x : Nat) := 281+x
set_option maxHeartbeats 3000000 in
theorem delta (x : Nat) (b : x<64) : total t p d (D x) = true ↔ x ∈ d := by
  rw [small _ (by unfold D;omega),Wedge.Glued.counter,if_pos (by unfold D;omega),start,
      if_neg (by unfold D;omega),decide_eq_true_eq]
  simp [D]
include h
set_option maxHeartbeats 3000000 in
theorem portPin (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (total t p d) (pos (slot x s)) := by
  obtain ⟨i,_,_,l,_⟩ := (h.sh.ports x).mp a
  have b : x < 64 := l ▸ col_lt p i
  apply posOk
  rw [beforeF (by unfold slot;omega),cell b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.sh.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 3000000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (total t p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : total t p d (D x)
  · exact right (portPin h x s ((delta _ ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 3000000 in
theorem absent (x : Nat) (b : x<64) (no : x ∉ d) :
    Valid (total t p d) (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : total t p d (slot x 0)
  · apply right;apply negOk;intro u
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at a
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.sh.ports x).mpr
    rcases Wedge.close h.ord (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
variable {r : List Nat} (sub : r ⊆ d)
include sub
set_option maxHeartbeats 3000000 in
theorem uniqueC (size : r.length=4) (nd : r.Nodup) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ x ∉ r ∧ y ∉ r ∧ x≠y) :
    Valid (total t p d) ((neg (slot x 0) ||| neg (slot x 1)) ||| (neg (slot y 0) ||| neg (slot y 1))) := by
  by_cases a : x ∈ d
  · apply right;apply absent h y ok.2.1;intro b
    have nd2 : (x::y::r).Nodup := by simp [ok.2.2.2.2,ok.2.2.1,ok.2.2.2.1,nd]
    have s : x::y::r ⊆ d := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact a
      rcases List.mem_cons.mp u with rfl|v
      · exact b
      exact sub v
    have := List.Nodup.length_le_of_subset nd2 s
    simp [size,h.sh.size] at this
  exact left (absent h x ok.1 a)

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def regularClause (x s : Nat) :=
  if mult x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
include h
set_option maxHeartbeats 3000000 in
theorem reg (x s : Nat) (e : eligible x s) (r : Wedge.Slack.regular ports t x) :
    Valid (total t p d) (regularClause x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  change (if t.contains x then mult x - 1 else if mult x = 0 then 1 else 0) = 0 at r
  unfold regularClause
  split
  · rename_i z
    have hx : x ∈ t := by
      apply Classical.byContradiction; intro m
      simp [m,z] at r
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  · rename_i z
    have m : x ∉ t := by
      intro hx
      have := e.2.2
      simp [hx] at r; omega
    have u := e.2.1
    apply negOk
    rw [beforeF (by unfold slot;omega)]
    intro a
    apply m; apply (h.present_iff b).mp
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · exact Or.inl a
    exact Or.inr a
set_option maxHeartbeats 3000000 in
theorem jointC (x s y a : Nat) (ok : eligible x s ∧ eligible y a ∧ x ≠ y) :
    Valid (total t p d) (regularClause x s ||| regularClause y a) := by
  rcases Wedge.Slack.pairCut h.sh (Or.inl rfl) h.sub x y ok.1.1 ok.2.1.1 ok.2.2 with r|r
  · exact left (reg h _ _ ok.1 r)
  exact right (reg h _ _ ok.2.1 r)
set_option maxHeartbeats 3000000 in
theorem endpointC (x s y a : Nat) (ok : eligible x s ∧ y<64 ∧ a<2 ∧ odd6 y) :
    Valid (total t p d) (regularClause x s ||| neg (endpoint y a)) := by
  obtain ⟨e,b,u,o⟩ := ok
  by_cases m : total t p d (endpoint y a)
  · rw [beforeF (by unfold endpoint;omega),atEnd b u] at m
    apply left; apply reg h _ _ e
    apply Wedge.Slack.endCut h.sh h.sub _ e.1
    have q := (Wedge.oddBudget h.sh (by decide)).1
    unfold endCol at m
    split at m
    · rw [m];exact o
    rw [q,m];exact o
  exact right (negOk m)
set_option maxHeartbeats 3000000 in
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Wedge.Glued.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)

variable (ext : Path → List Nat → Nat → Bool) (before : ∀ {d : List Nat} {x : Nat}, x ≤ 280 → ext p d x = assign p x)
include before
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      pos (endpoint (project x) (sheet x))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with z|⟨y,hy,r⟩
    · apply right
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)



end Q7.FiveReach

end
section
namespace Wedge.Glued
open Wedge
open Q7.FiveReach (middle basePhysical)
variable {p : Path}
theorem phaseTotal (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (Q7.FiveReach.total t0 p d)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [1578+x,1578+z]) := by
  let f := Q7.FiveReach.total t0 p d
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by unfold inside at bv;omega)]
    exact basePhysical _ bv
  have ext (v : Nat) (bv : inside v) : f (1578+v) = phase p v := by
    unfold inside at bv
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by omega),middle,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=1578+x) (by simp) (negOk h)
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+x) (by simp) (posOk h)
          · exact anyOk (x:=1578+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Fifth
open Wedge CertFive Q7.FiveReach
def Fits (r xs d : List Nat) := ∃ x ∈ xs, x ∈ d ∧ d ⊆ r ++ [x]
variable {r xs d t : List Nat} {p : Path}
theorem pick (fit : Fits r xs d) (ok : ∀ x ∈ xs, x<64) :
    CertFive.Valid (Q7.FiveReach.total t p d) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,a,b,_⟩ := fit
  exact anyOk (g:=fun x => pos (D x)) a (posOk ((delta _ (ok _ a)).mpr b))
theorem gone (h : Physical d t p) (fit : Fits r xs d) (y : Nat)
    (ok : y<64 ∧ y ∉ r ∧ y ∉ xs) :
    CertFive.Valid (Q7.FiveReach.total t p d) (neg (slot y 0) ||| neg (slot y 1)) := by
  apply absent h _ ok.1
  obtain ⟨x,a,_,b⟩ := fit
  intro m
  have z := (List.mem_append.mp (b m)).resolve_left ok.2.1
  exact ok.2.2 ((List.mem_singleton.mp z).symm ▸ a)

end Wedge.Fifth

end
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^7130-1)/3)).log2 / 2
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
namespace Q7.FiveReach.Reuse27
open CertFive Wedge Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72018749874179)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387)))) (.fork (.fork (leaf 37933755179011) (leaf 20342374440963)) (.fork (leaf 37935634227203) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 18] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276485) (leaf 4309253)) (.fork (leaf 4374789) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 39033669476355) (.fork (leaf 648721082183211673325238550535) (leaf 40133315338247))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 40133315338245) (leaf 653673446877058986332691415044)) (.fork (leaf 4227337) (.fork (leaf 4374793) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 61028197326863))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4309263) (leaf 4342031)))) (.fork (.fork (leaf 4374799) (.fork (leaf 18143082831881) (leaf 26940249612303))) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 4227345) (leaf 4342033)))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227349) (leaf 4276501)) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 47832446984199)))) (.fork (.fork (leaf 688339999733882083300511727622) (.fork (leaf 65426780774423) (leaf 4260119))) (.fork (leaf 4276503) (.fork (leaf 4325655) (leaf 4374807))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85216110813211) (leaf 85216110829595)) (.fork (leaf 85218258313243) (.fork (leaf 85216110796811) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 51129505521691) (.fork (leaf 51129237069845) (leaf 51131384569883)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 52229017165851))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870927) (leaf 52228882915343))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 30, 46] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 35736342732817) (leaf 53328528777233)))) (.fork (.fork (leaf 53330676293661) (leaf 53330676293649)) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 70925010083873) (leaf 4227361))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260129) (leaf 4325665)) (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 723006552590849304252500951044) (leaf 4227365))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358437) (leaf 4374821)) (.fork (leaf 727958917284660587363893002246) (.fork (leaf 34638307647527) (leaf 4260135)))) (.fork (.fork (leaf 4358439) (leaf 32438747504683)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4210987) (leaf 4292907))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4309291) (leaf 4358443)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95110776053773)))) (.fork (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))) (.fork (.fork (leaf 4227373) (leaf 4309293)) (.fork (leaf 4358445) (.fork (leaf 4374829) (leaf 61026049777679))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (leaf 4292911) (.fork (leaf 4358447) (leaf 35737416622125))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 98409982107699) (.fork (leaf 63225878470707) (leaf 98410250559539))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 57] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98414008655923) (leaf 31339772813363)) (.fork (leaf 64324987412501) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 4227381) (leaf 4243765))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 34638441930775)))) (.fork (.fork (leaf 34638307680279) (leaf 65425170161715)) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 767577834835439090877182820374))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)))) (.fork (.fork (leaf 35738356228151) (.fork (leaf 4260151) (leaf 4325687))) (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 66524279136309))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524816023605)) (.fork (leaf 772530199529286403885105479704) (.fork (leaf 70926620696633) (leaf 4358457)))) (.fork (.fork (leaf 33539064487963) (leaf 34638576050203)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 33539064504365))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20, 12, 60, 92] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 34638576148527))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70922862583841) (leaf 70922862567457)) (.fork (leaf 70922862534689) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 46734412128261)))) (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511814691661852196868)) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4309317))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 807196751205662006868798095366) (.fork (leaf 44535523123271) (leaf 4260167))) (.fork (leaf 57729259987013) (.fork (leaf 57729259986953) (leaf 57729796874309))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 52] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 57730333745221) (leaf 48933166948361)) (.fork (leaf 57729259970569) (.fork (leaf 57730333745161) (leaf 812149115309177476872504115208)))) (.fork (.fork (leaf 62129454063689) (leaf 66527500640329)) (.fork (leaf 4260169) (.fork (leaf 50033081294923) (leaf 58829174317131))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [44, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 44535523156043) (.fork (leaf 4243787) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 4391243))) (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 51132458688525))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 6] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 52232104534031)))) (.fork (.fork (leaf 61028197556239) (.fork (leaf 52232104501263) (leaf 61029271330831))) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [47, 55, 7] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 53332689952847) (leaf 4260175)))) (.fork (.fork (leaf 4292943) (leaf 44535523156041)) (.fork (leaf 53331750412365) (.fork (leaf 62127843434573) (leaf 44535523155985))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750412361) (leaf 44535523123217)) (.fork (leaf 62128917192783) (.fork (leaf 53331750412305) (leaf 62127843434513)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 62127843418185) (leaf 44535388905489))) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62127843418129))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62128917192721) (.fork (leaf 50033618231379) (leaf 63227757764691)))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603)) (.fork (leaf 4276563) (.fork (leaf 51133264076821) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 53332555800661) (.fork (leaf 4391253) (leaf 846815668756404478286534066198)))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522758)) (.fork (leaf 4211031) (.fork (leaf 48934106603593) (leaf 66526426882133)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 57] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 66526426865737)))) (.fork (.fork (leaf 66526963769417) (leaf 851768032564776548909739212824)) (.fork (leaf 4276569) (.fork (leaf 52233044189211) (leaf 51133398212635))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 53332555817045)))) (.fork (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 51133398294605))) (.fork (leaf 68725718605909) (.fork (leaf 68725718605901) (leaf 53332555767885))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 68725987057693) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 861672762837914890463374573596) (.fork (leaf 861672762837928402911926845468) (leaf 861672761804897222335639683100))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889394269) (leaf 4227421)) (.fork (leaf 4391261) (.fork (leaf 53332690034767) (leaf 53332690001999)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 866625127531762202371785605150) (leaf 866625127531766708720460546078))) (.fork (leaf 4325727) (.fork (leaf 4391263) (leaf 53332690051105))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555800609) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124802288148579)))) (.fork (.fork (leaf 124801751212067) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 17, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391267) (leaf 57731139264581)) (.fork (leaf 61029942616163) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 66527500755017) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 891386950410702958152473182248) (leaf 70926621089897)) (.fork (leaf 4260201) (.fork (leaf 4309353) (leaf 4358505)))) (.fork (.fork (leaf 59930565173323) (.fork (leaf 67627415068771) (leaf 61030076801099))) (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 68726792478765))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005)))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61030076637231) (leaf 61029808201775)) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 906244044492249402425136169006) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4309359) (leaf 4358511))) (.fork (leaf 4391279) (.fork (leaf 70926084202601) (leaf 62129856913457))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415221)))) (.fork (.fork (leaf 64329148440629) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 66528440377399)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 65428660084791) (.fork (leaf 66528440393833) (leaf 66528440295513))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926621122665) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 66528305946681) (leaf 66527500640313)))) (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4358521))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391289) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 137996964552763))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989)))) (.fork (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293))) (.fork (leaf 4235779) (.fork (leaf 70926889590897) (leaf 70926889590881))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889)))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4571523) (.fork (leaf 108311090339971) (leaf 108311895646339))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4571525) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109412615250051))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 101716168220809))) (.fork (leaf 128106594902153) (.fork (leaf 85221614641283) (leaf 85221748859011))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (leaf 985462536780692576485103419406)) (.fork (leaf 4489615) (.fork (leaf 117108525703317) (leaf 99516071190661))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [79, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 119311307055253) (leaf 134704470073493)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 118208171548823))) (.fork (leaf 118207768879239) (.fork (leaf 1005271996146404660473263865878) (leaf 119311441272983))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456855) (leaf 4522391)) (.fork (leaf 119307280507017) (.fork (leaf 88520954912905) (leaf 101715631349909)))) (.fork (.fork (leaf 119307280490633) (leaf 119307817394313)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 68, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 106115288539289) (leaf 4424089)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 105014032031895)))) (.fork (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766)) (.fork (leaf 106113677910169) (.fork (leaf 123705863954585) (leaf 106113677893785))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123705863938201) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4571559) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 130304007577645))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4489645))) (.fork (leaf 105015105904807) (.fork (leaf 131403384971431) (leaf 131404458746023))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015105871919) (leaf 131403384938639)) (.fork (leaf 131403384938543) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4489647))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 132503030833321)))) (.fork (.fork (leaf 132504104607917) (leaf 1074605100974805312646807699506)) (.fork (leaf 4522419) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 3 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4555189) (leaf 106115288703145))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 136901614182553) (.fork (leaf 141303955857593) (leaf 138001528610971))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 139100906021037) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405487))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 106115691389089)))) (.fork (.fork (leaf 141300197744801) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 125908377247941)))) (.fork (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020))) (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 114912724066501) (leaf 119311307448517))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 106, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4506053) (.fork (leaf 4587973) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076506712518494186946630))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4587975) (.fork (leaf 128107668906181) (leaf 119311039013001)))) (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 121510062301381)))) (.fork (.fork (leaf 114912724033677) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 70] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)) (.fork (leaf 4506061) (.fork (leaf 122609439695047) (leaf 123710025113807)))) (.fork (.fork (leaf 132507191877839) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 123709085573321))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [102, 104, 110, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132505178595529) (leaf 132506252353743)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 132506252353741)))) (.fork (.fork (leaf 132506252353737) (.fork (leaf 1148880900271092483464258256976) (leaf 1148880899717676649354309533776))) (.fork (leaf 1148876064014398190837610709072) (.fork (leaf 4424145) (leaf 4456913))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112, 120, 72, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100, 112, 72, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489681) (leaf 4587985)) (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 1153833264669796396540917596242)))) (.fork (.fork (leaf 4587987) (leaf 134704470204565)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [98, 122, 74] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 4440533) (.fork (leaf 4587989) (leaf 135804116164759)))) (.fork (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 122609976533079))) (.fork (leaf 135804653068439) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 43] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 123, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (leaf 122610379350171) (.fork (leaf 121510733439131) (leaf 121510733373595))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 123709890978005)))) (.fork (.fork (leaf 123709890977997) (leaf 121510733455565)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 123710025097375))) (.fork (leaf 141302345490653) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 133606032564323) (leaf 129208120270947)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 133605898084451)))) (.fork (.fork (leaf 133605897822307) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134705812644067) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 132506789404841))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128108608430249) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 132507057873069))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507191861423) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 141303419363537) (leaf 141303419347153)))) (.fork (.fork (leaf 141303419314385) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 128, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [116, 128, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716307) (leaf 138005287166179))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 135805995344051) (leaf 138005018599603)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (leaf 139104664576181) (.fork (leaf 134706483601589) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 1238016210652010589123188785268)))) (.fork (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983342708)) (.fork (leaf 141304224751861) (.fork (leaf 4424181) (leaf 4440565))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473333) (leaf 4522485)) (.fork (leaf 136905775538391) (.fork (leaf 136905775440087) (leaf 1242968575345848894931856703606)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4522487) (leaf 4555255))) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163835)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (leaf 138005018271867) (.fork (leaf 138004481663099) (leaf 138004481400955))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))) (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224751809))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250849) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1267728283084220674327277207680))) (.fork (leaf 1267728283084220674327277469824) (.fork (leaf 4424193) (leaf 4489729))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 3 (by decide)),⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 20 (by decide)),⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 99517546799151))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),(Wedge.Fifth.gone h fit 52 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 54 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117109733105711) (leaf 117110135758901)) (.fork (leaf 138003004481621) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (leaf 12886040640)) (.fork (leaf 13422362635) (.fork (leaf 14227767307) (leaf 15033171979))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 22 41 (by decide)),(uniqueC h sub rfl (by decide) 25 41 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩,⟨(jointC h 4 0 35 0 (by decide)),⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 15033524320) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (leaf 17046855806) (.fork (leaf 11677319203) (leaf 11678277678))))) :=
  ⟨⟨⟨(jointC h 4 1 47 0 (by decide)),(jointC h 4 1 55 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 4 0 62 0 (by decide)),(jointC h 4 1 62 0 (by decide))⟩⟩,⟨(jointC h 8 1 62 0 (by decide)),⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 14227767331)))) (.fork (.fork (leaf 15033172003) (leaf 16643981347)) (.fork (leaf 16912769148) (.fork (leaf 17046683683) (leaf 17046986878))))) :=
  ⟨⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 47 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 16 0 62 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 116559910174766)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (leaf 139649654702126) (.fork (leaf 105565196386356) (leaf 12080144436))))) :=
  ⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),⟨(jointC h 22 0 35 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 47 0 (by decide)),⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩,⟨(jointC h 22 0 62 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116560312827956) (leaf 138550545711156)) (.fork (leaf 139650057355316) (.fork (leaf 13087801408) (leaf 109964048269376)))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 123158187999296) (leaf 131954281152576))))) :=
  ⟨⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 25 0 62 0 (by decide)),⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩,⟨(jointC h 31 0 42 0 (by decide)),⟨(jointC h 31 0 47 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 16913031292) (leaf 17046683715))))) :=
  ⟨⟨⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 31 0 62 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 41 0 (by decide)),⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 0 47 0 (by decide))⟩⟩,⟨(jointC h 32 1 47 0 (by decide)),⟨(jointC h 32 1 61 0 (by decide)),(jointC h 32 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17047249022) (leaf 113263120072776)) (.fork (leaf 139651399532616) (.fork (leaf 113263388508236) (leaf 131955086458956)))) (.fork (.fork (leaf 139651667968076) (leaf 116562057658446)) (.fork (leaf 123159127523406) (.fork (leaf 131955220676686) (leaf 136353267253326))))) :=
  ⟨⟨⟨(jointC h 32 1 62 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩,⟨(jointC h 35 0 62 0 (by decide)),⟨(jointC h 37 0 38 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 37 0 62 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 47 0 (by decide)),⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138552290541646) (leaf 139651802185806)) (.fork (leaf 123159530176596) (.fork (leaf 131955623329876) (leaf 136353669906516)))) (.fork (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 123159664394326))) (.fork (leaf 138552827412566) (.fork (leaf 139652339056726) (leaf 131956428636256))))) :=
  ⟨⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 38 0 62 0 (by decide))⟩,⟨(jointC h 41 0 47 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 41 0 62 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩⟩,⟨(jointC h 42 0 61 0 (by decide)),⟨(jointC h 42 0 62 0 (by decide)),(jointC h 47 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (.fork (leaf 136355548954736) (leaf 138554572243056)))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (.fork (leaf 139654889193596) (leaf 2236427))))) :=
  ⟨⟨⟨(jointC h 47 0 59 0 (by decide)),(jointC h 47 0 61 0 (by decide))⟩,⟨(jointC h 47 0 62 0 (by decide)),⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 55 0 62 0 (by decide)),(jointC h 59 0 61 0 (by decide))⟩,⟨(jointC h 59 0 62 0 (by decide)),⟨(jointC h 61 0 62 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2465803) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))) (.fork (.fork (leaf 2727947) (.fork (leaf 2891787) (leaf 3022859))) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3121291))))) :=
  ⟨⟨⟨(endpointC h 4 0 21 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 37 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 55 0 (by decide))⟩⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3350539) (leaf 3350667)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3514507)))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3678347) (.fork (leaf 3743755) (leaf 3743883))))) :=
  ⟨⟨⟨(endpointC h 4 0 11 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩,⟨(endpointC h 4 0 19 1 (by decide)),⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 0 35 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 3481747) (leaf 2236451)))) (.fork (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2531363))) (.fork (leaf 2629667) (.fork (leaf 2727971) (leaf 2744355))))) :=
  ⟨⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩,⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 8 1 19 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 21 0 (by decide)),⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2891811) (leaf 3088419)) (.fork (leaf 3121187) (.fork (leaf 3350691) (leaf 3481763)))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678371) (.fork (leaf 3743779) (leaf 3743907))))) :=
  ⟨⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 0 61 0 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 35 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940387) (leaf 3940515)) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 21543370798)))) (.fork (.fork (leaf 22348677166) (.fork (leaf 25569902638) (leaf 27448950830))) (.fork (leaf 28522692654) (.fork (leaf 29327999022) (leaf 30670176302))))) :=
  ⟨⟨⟨(endpointC h 16 0 47 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 37 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩⟩,⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 22 0 25 1 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280789038) (leaf 33891401774)) (.fork (leaf 21543419956) (.fork (leaf 23690903604) (leaf 24764645428)))) (.fork (.fork (leaf 28522741812) (leaf 30670225460)) (.fork (leaf 32280838196) (.fork (leaf 33891450932) (leaf 20335558720))))) :=
  ⟨⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 47 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩,⟨(endpointC h 25 0 47 1 (by decide)),⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 22348824640) (.fork (leaf 22885695552) (leaf 23019913280)))) (.fork (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25301614656))) (.fork (leaf 27449098304) (.fork (leaf 28522840128) (leaf 29328146496))))) :=
  ⟨⟨⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 41 0 (by decide)),(endpointC h 31 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 47 0 (by decide)),⟨(endpointC h 31 0 55 0 (by decide)),(endpointC h 31 0 59 0 (by decide))⟩⟩,⟨(endpointC h 31 0 11 1 (by decide)),⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670323776) (leaf 32280936512)) (.fork (leaf 33891549248) (.fork (leaf 2236483) (leaf 2482243)))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2728003) (.fork (leaf 2891843) (leaf 3088451))))) :=
  ⟨⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩,⟨(endpointC h 31 0 59 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩,⟨(endpointC h 32 0 37 0 (by decide)),⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121219) (leaf 3350723)) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099)))) (.fork (.fork (leaf 3678403) (.fork (leaf 3743811) (leaf 3743939))) (.fork (leaf 3776707) (.fork (leaf 3940547) (leaf 4071619))))) :=
  ⟨⟨⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 0 35 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4137155) (leaf 20335624264)) (.fork (leaf 21543583816) (.fork (leaf 23691067464) (leaf 25570115656)))) (.fork (.fork (leaf 21543632974) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 28522954830) (leaf 32281051214))))) :=
  ⟨⟨⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 22 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩,⟨(endpointC h 38 0 61 0 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 33354793038) (leaf 18322456660)) (.fork (leaf 21543682132) (.fork (leaf 22348988500) (leaf 23691165780)))) (.fork (.fork (leaf 24764907604) (.fork (leaf 28523003988) (leaf 32281100372))) (.fork (leaf 33891713108) (.fork (leaf 28523020374) (leaf 32281116758))))) :=
  ⟨⟨⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩,⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 37 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩⟩,⟨(endpointC h 41 0 59 1 (by decide)),⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543780448) (leaf 22349086816)) (.fork (leaf 24765005920) (.fork (leaf 25570312288) (leaf 27449360480)))) (.fork (.fork (leaf 28523102304) (leaf 30670585952)) (.fork (leaf 21543911536) (.fork (leaf 23691395184) (leaf 25302007920))))) :=
  ⟨⟨⟨(endpointC h 47 0 31 0 (by decide)),(endpointC h 47 0 37 0 (by decide))⟩,⟨(endpointC h 47 0 55 0 (by decide)),⟨(endpointC h 47 0 61 0 (by decide)),(endpointC h 47 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 19 1 (by decide)),(endpointC h 47 0 35 1 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25570443376) (leaf 27449491568)) (.fork (leaf 28523233392) (.fork (leaf 30670717040) (leaf 22349283448)))) (.fork (.fork (leaf 23691460728) (.fork (leaf 24765202552) (leaf 25570508920))) (.fork (leaf 28523298936) (.fork (leaf 30133911672) (leaf 30670782584))))) :=
  ⟨⟨⟨(endpointC h 55 0 61 0 (by decide)),(endpointC h 55 0 11 1 (by decide))⟩,⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 59 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 47 0 (by decide)),⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 61 0 (by decide))⟩⟩,⟨(endpointC h 59 0 19 1 (by decide)),⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32281395320) (leaf 18322784380)) (.fork (leaf 21544009852) (.fork (leaf 23691493500) (leaf 24765235324)))) (.fork (.fork (leaf 28523331708) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 32281428092) (leaf 17517494398))))) :=
  ⟨⟨⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩,⟨(endpointC h 61 0 31 0 (by decide)),⟨(endpointC h 61 0 47 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩,⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 62 0 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 17651712126) (leaf 18322800766)) (.fork (leaf 20201848958) (.fork (leaf 20336066686) (leaf 20738719870)))) (.fork (.fork (leaf 20872937598) (.fork (leaf 21544026238) (leaf 22080897150))) (.fork (leaf 22349332606) (.fork (leaf 22483550334) (leaf 22886203518))))) :=
  ⟨⟨⟨(endpointC h 62 0 2 0 (by decide)),(endpointC h 62 0 7 0 (by decide))⟩,⟨(endpointC h 62 0 21 0 (by decide)),⟨(endpointC h 62 0 22 0 (by decide)),(endpointC h 62 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 26 0 (by decide)),⟨(endpointC h 62 0 31 0 (by decide)),(endpointC h 62 0 35 0 (by decide))⟩⟩,⟨(endpointC h 62 0 37 0 (by decide)),⟨(endpointC h 62 0 38 0 (by decide)),(endpointC h 62 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23020421246) (leaf 23691509886)) (.fork (leaf 24765251710) (.fork (leaf 25302122622) (leaf 25570558078)))) (.fork (.fork (leaf 27449606270) (leaf 27852259454)) (.fork (leaf 28523348094) (.fork (leaf 28791783550) (leaf 28926001278))))) :=
  ⟨⟨⟨(endpointC h 62 0 42 0 (by decide)),(endpointC h 62 0 47 0 (by decide))⟩,⟨(endpointC h 62 0 55 0 (by decide)),⟨(endpointC h 62 0 59 0 (by decide)),(endpointC h 62 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 11 1 (by decide)),(endpointC h 62 0 14 1 (by decide))⟩,⟨(endpointC h 62 0 19 1 (by decide)),⟨(endpointC h 62 0 21 1 (by decide)),(endpointC h 62 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328654462) (leaf 30133960830)) (.fork (leaf 30670831742) (.fork (leaf 30939267198) (leaf 31476138110)))) (.fork (.fork (leaf 31610355838) (.fork (leaf 32281444478) (leaf 32549879934))) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))) :=
  ⟨⟨⟨(endpointC h 62 0 25 1 (by decide)),(endpointC h 62 0 31 1 (by decide))⟩,⟨(endpointC h 62 0 35 1 (by decide)),⟨(endpointC h 62 0 37 1 (by decide)),(endpointC h 62 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 42 1 (by decide)),⟨(endpointC h 62 0 47 1 (by decide)),(endpointC h 62 0 49 1 (by decide))⟩⟩,⟨(endpointC h 62 0 55 1 (by decide)),⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72018749874179)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (.fork (leaf 4399639) (leaf 11545476112387)))) (.fork (.fork (leaf 37933755179011) (leaf 20342374440963)) (.fork (leaf 37935634227203) (.fork (leaf 643768717489364360317315907589) (leaf 4243717)))))) (.fork (.fork (.fork (.fork (leaf 4276485) (leaf 4309253)) (.fork (leaf 4374789) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 39033669476355) (.fork (leaf 648721082183211673325238550535) (leaf 40133315338247))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 653673446877058986332691415044)) (.fork (leaf 4227337) (.fork (leaf 4374793) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 44535522664463) (leaf 61028197326863))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4309263) (leaf 4342031)))) (.fork (.fork (leaf 4374799) (.fork (leaf 18143082831881) (leaf 26940249612303))) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (.fork (leaf 4227345) (leaf 4342033)))) (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4276501)) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 47832446984199)))) (.fork (.fork (leaf 688339999733882083300511727622) (.fork (leaf 65426780774423) (leaf 4260119))) (.fork (leaf 4276503) (.fork (leaf 4325655) (leaf 4374807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85216110813211) (leaf 85216110829595)) (.fork (leaf 85218258313243) (.fork (leaf 85216110796811) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4374811) (leaf 18143888236565)) (.fork (leaf 51129505521691) (.fork (leaf 51129237069845) (leaf 51131384569883)))) (.fork (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 52229017165851))) (.fork (leaf 17044242358287) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) (.fork (.fork (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (.fork (leaf 35736342732817) (leaf 53328528777233)))) (.fork (.fork (leaf 53330676293661) (leaf 53330676293649)) (.fork (leaf 713101823203226734181224775704) (.fork (leaf 70925010083873) (leaf 4227361))))) (.fork (.fork (.fork (leaf 4260129) (leaf 4325665)) (.fork (leaf 4342049) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 723006552590849304252500951044) (leaf 4227365))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358437) (leaf 4374821)) (.fork (leaf 727958917284660587363893002246) (.fork (leaf 34638307647527) (leaf 4260135)))) (.fork (.fork (leaf 4358439) (leaf 32438747504683)) (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4358443)) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95110776053773)))) (.fork (.fork (leaf 95115071037483) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))) (.fork (.fork (leaf 4227373) (leaf 4309293)) (.fork (leaf 4358445) (.fork (leaf 4374829) (leaf 61026049777679))))) (.fork (.fork (.fork (leaf 61027123585039) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (leaf 747768376060085868192602603558) (.fork (leaf 747768374289135386171611070478) (leaf 4210991))) (.fork (leaf 4292911) (.fork (leaf 4358447) (leaf 35737416622125))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 32439284441139) (leaf 63225610018867)) (.fork (leaf 98409982107699) (.fork (leaf 63225878470707) (leaf 98410250559539))))) (.fork (.fork (.fork (leaf 98414008655923) (leaf 31339772813363)) (.fork (leaf 64324987412501) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)))) (.fork (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 4227381) (leaf 4243765)))))) (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 4374837) (leaf 34638441930775)))) (.fork (.fork (leaf 34638307680279) (leaf 65425170161715)) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 767577834835439090877182820374))))) (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)) (.fork (leaf 767577834835439091427274276886) (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)))) (.fork (.fork (leaf 35738356228151) (.fork (leaf 4260151) (leaf 4325687))) (.fork (leaf 4358455) (.fork (leaf 35737953558581) (leaf 66524279136309))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524816023605)) (.fork (leaf 772530199529286403885105479704) (.fork (leaf 70926620696633) (leaf 4358457)))) (.fork (.fork (leaf 33539064487963) (leaf 34638576050203)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 68723570860077) (leaf 35738221977645)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 34638576148527)))))) (.fork (.fork (.fork (.fork (leaf 70922862583841) (leaf 70922862567457)) (.fork (leaf 70922862534689) (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)))) (.fork (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)) (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849)))) (.fork (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 46734412161093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 46734412128261)))) (.fork (.fork (leaf 802244386511814693860875452420) (leaf 802244386511814691661852196868)) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4309317))))) (.fork (.fork (.fork (leaf 4342085) (leaf 4391237)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 807196751205662006868798095366) (.fork (leaf 44535523123271) (leaf 4260167))) (.fork (leaf 57729259987013) (.fork (leaf 57729259986953) (leaf 57729796874309)))))) (.fork (.fork (.fork (.fork (leaf 57730333745221) (leaf 48933166948361)) (.fork (leaf 57729259970569) (.fork (leaf 57730333745161) (leaf 812149115309177476872504115208)))) (.fork (.fork (leaf 62129454063689) (leaf 66527500640329)) (.fork (leaf 4260169) (.fork (leaf 50033081294923) (leaf 58829174317131))))) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 817101480593356629586108497930)) (.fork (leaf 44535523156043) (.fork (leaf 4243787) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4342091) (leaf 4391243))) (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 51132458688525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)))) (.fork (.fork (leaf 822053845287203943693542834244) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))))) (.fork (.fork (.fork (leaf 4342093) (leaf 4391245)) (.fork (leaf 43435743043599) (.fork (leaf 61029271330891) (leaf 52232104534031)))) (.fork (.fork (leaf 61028197556239) (.fork (leaf 52232104501263) (leaf 61029271330831))) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))))) (.fork (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726)) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 53332689952847) (leaf 4260175)))) (.fork (.fork (leaf 4292943) (leaf 44535523156041)) (.fork (leaf 53331750412365) (.fork (leaf 62127843434573) (leaf 44535523155985))))) (.fork (.fork (.fork (leaf 53331750412361) (leaf 44535523123217)) (.fork (leaf 62128917192783) (.fork (leaf 53331750412305) (leaf 62127843434513)))) (.fork (.fork (leaf 53331750395977) (.fork (leaf 62127843418185) (leaf 44535388905489))) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62127843418129)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62128917192721) (.fork (leaf 50033618231379) (leaf 63227757764691)))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 48934106603603)) (.fork (leaf 4276563) (.fork (leaf 51133264076821) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)) (.fork (leaf 53332555800661) (.fork (leaf 4391253) (leaf 846815668756404478286534066198)))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756404478836625522758)) (.fork (leaf 4211031) (.fork (leaf 48934106603593) (leaf 66526426882133)))))) (.fork (.fork (.fork (.fork (leaf 53332287348809) (leaf 66526963769431)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 66526426865737)))) (.fork (.fork (leaf 66526963769417) (leaf 851768032564776548909739212824)) (.fork (leaf 4276569) (.fork (leaf 52233044189211) (leaf 51133398212635))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 52232909840411)) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 53332555817045)))) (.fork (.fork (leaf 53332555817037) (.fork (leaf 68725987057755) (leaf 51133398294605))) (.fork (leaf 68725718605909) (.fork (leaf 68725718605901) (leaf 53332555767885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 68725987057693) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 861672762837914890463374573596) (.fork (leaf 861672762837928402911926845468) (leaf 861672761804897222335639683100))))) (.fork (.fork (.fork (leaf 70926889394269) (leaf 4227421)) (.fork (leaf 4391261) (.fork (leaf 53332690034767) (leaf 53332690001999)))) (.fork (.fork (leaf 53332689936415) (.fork (leaf 866625127531762202371785605150) (leaf 866625127531766708720460546078))) (.fork (leaf 4325727) (.fork (leaf 4391263) (leaf 53332690051105)))))) (.fork (.fork (.fork (.fork (leaf 53332555800609) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))) (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4366867) (.fork (leaf 4391265) (leaf 124802288148579)))) (.fork (.fork (leaf 124801751212067) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391267) (leaf 57731139264581)) (.fork (leaf 61029942616163) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 66527500755017) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 891386950410702958152473182248) (leaf 70926621089897)) (.fork (leaf 4260201) (.fork (leaf 4309353) (leaf 4358505)))) (.fork (.fork (leaf 59930565173323) (.fork (leaf 67627415068771) (leaf 61030076801099))) (.fork (leaf 67627146567755) (.fork (leaf 62129722712109) (leaf 68726792478765)))))) (.fork (.fork (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 68726792233005)))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 61030076637231) (leaf 61029808201775)) (.fork (leaf 906244044492244896076461097006) (.fork (leaf 906244044492249402425136169006) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4309359) (leaf 4358511))) (.fork (leaf 4391279) (.fork (leaf 70926084202601) (leaf 62129856913457))))))) (.fork (.fork (.fork (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 4391281)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415221)))) (.fork (.fork (leaf 64329148440629) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329300565)) (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 66528440377399)))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 65428660084791) (.fork (leaf 66528440393833) (leaf 66528440295513))))) (.fork (.fork (.fork (leaf 70926621122665) (leaf 66528306077785)) (.fork (leaf 66528306077753) (.fork (leaf 66528305946681) (leaf 66527500640313)))) (.fork (.fork (leaf 931005867666333557036501631032) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4358521))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391289) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 137996964552763))))) (.fork (.fork (.fork (leaf 940910596906454227163330347068) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4292989)))) (.fork (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4391293))) (.fork (leaf 4235779) (.fork (leaf 70926889590897) (leaf 70926889590881)))))) (.fork (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889)))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4571523) (.fork (leaf 108311090339971) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 960700713901814876047806603268) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4571525) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110511187370117)))) (.fork (.fork (leaf 110512261111941) (.fork (leaf 110512261243017) (leaf 101716168220809))) (.fork (leaf 128106594902153) (.fork (leaf 85221614641283) (leaf 85221748859011)))))) (.fork (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (leaf 985462536780692576485103419406)) (.fork (leaf 4489615) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 1000319631452557347465475424276) (.fork (leaf 119311307055253) (leaf 134704470073493)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4522389) (leaf 118208171548823))) (.fork (leaf 118207768879239) (.fork (leaf 1005271996146404660473263865878) (leaf 119311441272983)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4522391)) (.fork (leaf 119307280507017) (.fork (leaf 88520954912905) (leaf 101715631349909)))) (.fork (.fork (leaf 119307280490633) (leaf 119307817394313)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))))) (.fork (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 106115288539289) (leaf 4424089)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4489629) (leaf 105014032031895)))) (.fork (.fork (leaf 122608365592731) (leaf 1025081454921766890906921844766)) (.fork (leaf 106113677910169) (.fork (leaf 123705863954585) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 123705863938201) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517413499013) (leaf 125906229502117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4473255)) (.fork (leaf 4571559) (.fork (leaf 128104447402121) (leaf 1049843277800734667185862017064))))) (.fork (.fork (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)) (.fork (leaf 1049843277505555235159850156072) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561)))))) (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390243373) (.fork (leaf 103915728511021) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4489645))) (.fork (leaf 105015105904807) (.fork (leaf 131403384971431) (leaf 131404458746023))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105015105871919) (leaf 131403384938639)) (.fork (leaf 131403384938543) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4489647))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 132503030849709) (.fork (leaf 106114751766697) (leaf 132503030833321)))) (.fork (.fork (leaf 132504104607917) (leaf 1074605100974805312646807699506)) (.fork (leaf 4522419) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465521065160616904392756)))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)) (.fork (leaf 1079540540559590555808458506292) (.fork (leaf 1079557465668652625655670014100) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4522421) (.fork (leaf 4555189) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 136901614280857)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 136901614182553) (.fork (leaf 141303955857593) (leaf 138001528610971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557187757) (leaf 103916399665325)) (.fork (leaf 139100906021037) (.fork (leaf 106115557138605) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 103915996946589)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 106115691389089)))) (.fork (.fork (leaf 141300197744801) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))))) (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4571585)))) (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 117111478853765) (leaf 125908377247941)))) (.fork (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 1119166712108022117865006071876) (leaf 1119166711812874212685653246020))) (.fork (leaf 1119161876109595754168954421316) (.fork (leaf 114912724066501) (leaf 119311307448517)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424133) (leaf 4473285)) (.fork (leaf 4506053) (.fork (leaf 4587973) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 1124119076506712518494186946630))))) (.fork (.fork (.fork (leaf 114912858284231) (leaf 119311441666247)) (.fork (leaf 4587975) (.fork (leaf 128107668906181) (leaf 119311039013001)))) (.fork (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656))) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4587977) (leaf 120410416455883)) (.fork (leaf 1134023806189564056888371396682) (.fork (leaf 114912858317003) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 121510062301381)))) (.fork (.fork (leaf 114912724033677) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860))) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 123709890896077)) (.fork (leaf 4506061) (.fork (leaf 122609439695047) (leaf 123710025113807)))) (.fork (.fork (leaf 132507191877839) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 132505178595533) (leaf 123709085573321))))) (.fork (.fork (.fork (leaf 132505178595529) (leaf 132506252353743)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 132506252353741)))) (.fork (.fork (leaf 132506252353737) (.fork (leaf 1148880900271092483464258256976) (leaf 1148880899717676649354309533776))) (.fork (leaf 1148876064014398190837610709072) (.fork (leaf 4424145) (leaf 4456913)))))) (.fork (.fork (.fork (.fork (leaf 4489681) (leaf 4587985)) (.fork (leaf 120410953392339) (.fork (leaf 133605092925651) (leaf 1153833264669796396540917596242)))) (.fork (.fork (leaf 4587987) (leaf 134704470204565)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))))) (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 136905641107669)) (.fork (leaf 4440533) (.fork (leaf 4587989) (leaf 135804116164759)))) (.fork (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 122609976533079))) (.fork (leaf 135804653068439) (.fork (leaf 1163737994057491022557568614486) (leaf 136905775325399))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043081) (leaf 119311441666201)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (leaf 122610379350171) (.fork (leaf 121510733439131) (leaf 121510733373595)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 123709890978005)))) (.fork (.fork (leaf 123709890977997) (leaf 121510733455565)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 123710025195735) (leaf 123710025195727)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 123710025097375))) (.fork (leaf 141302345490653) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))))) (.fork (.fork (.fork (leaf 133606032564323) (leaf 129208120270947)) (.fork (leaf 127008828317795) (.fork (leaf 127008828055651) (leaf 133605898084451)))) (.fork (.fork (leaf 133605897822307) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4588003)))))) (.fork (.fork (.fork (.fork (leaf 134705812644067) (leaf 134705544192197)) (.fork (leaf 1198399711211152762293703704676) (.fork (leaf 4588005) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 132506789404841))))) (.fork (.fork (.fork (leaf 128108608430249) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 131407411962059) (.fork (leaf 138004481728715) (leaf 132507057873069)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590573)))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 132507192107241)) (.fork (leaf 141303419363565) (.fork (leaf 141303419363537) (leaf 141303419347153)))) (.fork (.fork (leaf 141303419314385) (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064))) (.fork (leaf 1228113899115955198962762645616) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)))))) (.fork (.fork (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4588017) (leaf 135806129692899)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716307) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 135805995344051) (leaf 138005018599603)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (leaf 139104664576181) (.fork (leaf 134706483601589) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 1238016210652010589123188785268)))) (.fork (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983342708)) (.fork (leaf 141304224751861) (.fork (leaf 4424181) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4473333) (leaf 4522485)) (.fork (leaf 136905775538391) (.fork (leaf 136905775440087) (leaf 1242968575345848894931856703606)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4522487) (leaf 4555255))) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))))) (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4497955)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4588025))))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163835)))) (.fork (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555))) (.fork (leaf 138005018271867) (.fork (leaf 138004481663099) (leaf 138004481400955)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))) (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250849) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1267728283084220674327277207680))) (.fork (leaf 1267728283084220674327277469824) (.fork (leaf 4424193) (leaf 4489729)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 1105927)) (.fork (leaf 1122313) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1400875) (.fork (leaf 1515577) (leaf 1548349)))) (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753)))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))) (.fork (.fork (.fork (leaf 1908841) (leaf 1925227)) (.fork (leaf 1957999) (.fork (leaf 1974385) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 99517546799151)))))) (.fork (.fork (.fork (.fork (leaf 117109733105711) (leaf 117110135758901)) (.fork (leaf 138003004481621) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (leaf 12886040640)) (.fork (leaf 13422362635) (.fork (leaf 14227767307) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))) (.fork (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270))) (.fork (leaf 17046855806) (.fork (leaf 11677319203) (leaf 11678277678)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 14227767331)))) (.fork (.fork (leaf 15033172003) (leaf 16643981347)) (.fork (leaf 16912769148) (.fork (leaf 17046683683) (leaf 17046986878))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 105564793733166)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 116559910174766)))) (.fork (.fork (leaf 123156980039726) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (leaf 139649654702126) (.fork (leaf 105565196386356) (leaf 12080144436)))))) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 138550545711156)) (.fork (leaf 139650057355316) (.fork (leaf 13087801408) (leaf 109964048269376)))) (.fork (.fork (leaf 113262583201856) (leaf 116561118134336)) (.fork (leaf 117660629778496) (.fork (leaf 123158187999296) (leaf 131954281152576))))) (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 15033172035))) (.fork (leaf 15033983072) (.fork (leaf 16913031292) (leaf 17046683715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17047249022) (leaf 113263120072776)) (.fork (leaf 139651399532616) (.fork (leaf 113263388508236) (leaf 131955086458956)))) (.fork (.fork (leaf 139651667968076) (leaf 116562057658446)) (.fork (leaf 123159127523406) (.fork (leaf 131955220676686) (leaf 136353267253326))))) (.fork (.fork (.fork (leaf 138552290541646) (leaf 139651802185806)) (.fork (leaf 123159530176596) (.fork (leaf 131955623329876) (leaf 136353669906516)))) (.fork (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 123159664394326))) (.fork (leaf 138552827412566) (.fork (leaf 139652339056726) (leaf 131956428636256)))))) (.fork (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (.fork (leaf 136355548954736) (leaf 138554572243056)))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (.fork (leaf 139654889193596) (leaf 2236427))))) (.fork (.fork (.fork (leaf 2465803) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))) (.fork (.fork (leaf 2727947) (.fork (leaf 2891787) (leaf 3022859))) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3121291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3350539) (leaf 3350667)) (.fork (leaf 3481611) (.fork (leaf 3481739) (leaf 3514507)))) (.fork (.fork (leaf 3530891) (leaf 3580043)) (.fork (leaf 3678347) (.fork (leaf 3743755) (leaf 3743883))))) (.fork (.fork (.fork (leaf 3940491) (leaf 4071563)) (.fork (leaf 4137099) (.fork (leaf 3481747) (leaf 2236451)))) (.fork (.fork (leaf 2465827) (.fork (leaf 2482211) (leaf 2531363))) (.fork (leaf 2629667) (.fork (leaf 2727971) (leaf 2744355)))))) (.fork (.fork (.fork (.fork (leaf 2891811) (leaf 3088419)) (.fork (leaf 3121187) (.fork (leaf 3350691) (leaf 3481763)))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678371) (.fork (leaf 3743779) (leaf 3743907))))) (.fork (.fork (.fork (leaf 3940387) (leaf 3940515)) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 21543370798)))) (.fork (.fork (leaf 22348677166) (.fork (leaf 25569902638) (leaf 27448950830))) (.fork (leaf 28522692654) (.fork (leaf 29327999022) (leaf 30670176302))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32280789038) (leaf 33891401774)) (.fork (leaf 21543419956) (.fork (leaf 23690903604) (leaf 24764645428)))) (.fork (.fork (leaf 28522741812) (leaf 30670225460)) (.fork (leaf 32280838196) (.fork (leaf 33891450932) (leaf 20335558720))))) (.fork (.fork (.fork (leaf 20738211904) (leaf 20872429632)) (.fork (leaf 22348824640) (.fork (leaf 22885695552) (leaf 23019913280)))) (.fork (.fork (leaf 23691001920) (.fork (leaf 24764743744) (leaf 25301614656))) (.fork (leaf 27449098304) (.fork (leaf 28522840128) (leaf 29328146496)))))) (.fork (.fork (.fork (.fork (leaf 30670323776) (leaf 32280936512)) (.fork (leaf 33891549248) (.fork (leaf 2236483) (leaf 2482243)))) (.fork (.fork (leaf 2531395) (leaf 2629699)) (.fork (leaf 2728003) (.fork (leaf 2891843) (leaf 3088451))))) (.fork (.fork (.fork (leaf 3121219) (leaf 3350723)) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3580099)))) (.fork (.fork (leaf 3678403) (.fork (leaf 3743811) (leaf 3743939))) (.fork (leaf 3776707) (.fork (leaf 3940547) (leaf 4071619)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4137155) (leaf 20335624264)) (.fork (leaf 21543583816) (.fork (leaf 23691067464) (leaf 25570115656)))) (.fork (.fork (leaf 21543632974) (leaf 25301729358)) (.fork (leaf 25570164814) (.fork (leaf 28522954830) (leaf 32281051214))))) (.fork (.fork (.fork (leaf 33354793038) (leaf 18322456660)) (.fork (leaf 21543682132) (.fork (leaf 22348988500) (leaf 23691165780)))) (.fork (.fork (leaf 24764907604) (.fork (leaf 28523003988) (leaf 32281100372))) (.fork (leaf 33891713108) (.fork (leaf 28523020374) (leaf 32281116758)))))) (.fork (.fork (.fork (.fork (leaf 21543780448) (leaf 22349086816)) (.fork (leaf 24765005920) (.fork (leaf 25570312288) (leaf 27449360480)))) (.fork (.fork (leaf 28523102304) (leaf 30670585952)) (.fork (leaf 21543911536) (.fork (leaf 23691395184) (leaf 25302007920))))) (.fork (.fork (.fork (leaf 25570443376) (leaf 27449491568)) (.fork (leaf 28523233392) (.fork (leaf 30670717040) (leaf 22349283448)))) (.fork (.fork (leaf 23691460728) (.fork (leaf 24765202552) (leaf 25570508920))) (.fork (leaf 28523298936) (.fork (leaf 30133911672) (leaf 30670782584))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32281395320) (leaf 18322784380)) (.fork (leaf 21544009852) (.fork (leaf 23691493500) (leaf 24765235324)))) (.fork (.fork (leaf 28523331708) (leaf 30133944444)) (.fork (leaf 30670815356) (.fork (leaf 32281428092) (leaf 17517494398))))) (.fork (.fork (.fork (leaf 17651712126) (leaf 18322800766)) (.fork (leaf 20201848958) (.fork (leaf 20336066686) (leaf 20738719870)))) (.fork (.fork (leaf 20872937598) (.fork (leaf 21544026238) (leaf 22080897150))) (.fork (leaf 22349332606) (.fork (leaf 22483550334) (leaf 22886203518)))))) (.fork (.fork (.fork (.fork (leaf 23020421246) (leaf 23691509886)) (.fork (leaf 24765251710) (.fork (leaf 25302122622) (leaf 25570558078)))) (.fork (.fork (leaf 27449606270) (leaf 27852259454)) (.fork (leaf 28523348094) (.fork (leaf 28791783550) (leaf 28926001278))))) (.fork (.fork (.fork (leaf 29328654462) (leaf 30133960830)) (.fork (leaf 30670831742) (.fork (leaf 30939267198) (leaf 31476138110)))) (.fork (.fork (leaf 31610355838) (.fork (leaf 32281444478) (leaf 32549879934))) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [307103758846492568336764928,35421460036242077421573,43893531317140859200334999466348551,513829190448619188720341002,62721974620447916003347,36348583872420101510567642270797846,200727545010089187232405967261389066266,2795589178279578608743152335584827031729545696354209435683,43567507215594198805125342282715173,42512821916204311943080085215842343,180786690887057399296261342489443831849,3763488851832612090560235606066,2341300876828104719811335405163223560130611,180786690887057399296261375476134842421,32886730854116157514563312765433374896712696565818,4496476306026850073976747790398,29856974738307891843248747082846274,25151990491887668129870123727786052,334986226631124635566015799560618381382,24502874215652748996693369538678856,22068687851214777970012097658523724,40891873363221060489675871935041614,289791500574969112473477099017311227983,204715716399240931661029344854877540433,43567269502090665129625028923592788,36348583872420101366445856051204181,4753999269073820604872522731608,3169205089899514502266808701017,34400878286054996355003299541553244,334986226631124635566015735788138664029,140940972127,36602664120129122504806,2439314167801031911181859215795346656301161,281815159004971260743622292214492958828,3644650234838908665822849798253,337644682622678749505226878858565652592,271179793743935201530920368754601496689,24989711405599679413259709092335731,147387617396,129130860665,42269670743487100654289191162679419,29856974738307892383682901658996860,146314006656,139865002113,149533528194,136650199172,140938743944,32027168942542960988298,146311647373,146312695950,334985983202574757716887362800646361231,142013272208,27304225998921011302547,142011240596,310731422901973498258526358,1287211731688800043706501192404475069912759643485245592,42918648374063510722972253082226842,3288099320137791868688260272283,3288099321908733349556975440028,1484759985806680735895459857299617038740705919328587934,1677031148742581720629928332301936687190176,2991094064391856910206391095458,3268289863133344097525284802723,26854801702185222375792807223038117,28337441763843861024935,2308633105638714030301140929565540371140776,28558900489821458316007685877665962,310731423911032702999990443,233962301564951795799709967101868380335,2206991148294064896001969964121238533673771585601999573169,3169281252668872079474821173427,212692057335377215059369014069516308663,3624840776063483376198047174841,3169205088866370713557492830397,26936109646286007343011323707789502,43162096766047774152942870219264191,24989711368122979023220606944547009,244597423605431251298635693903765213378,220668398865760987745790957904384790724,43242750948432238402841872903016646,180786690857339584946068513693184037063,271180037251692689122488069898568995017,271179793743935201531046476141237637322,30830530399284353119650688324735179,41216362200273177273388948142854350,281816538773338266188432059822844940495,29856945013239396743135804331036886,285803329829594543882776625237187825881,25962722349988821341376621411569885,38944454997077333360948870497734884,25962752089563983969351706162401511,289791500535351403257753963260164870378,760349891013496714025773096096321950924712764856275180,4912455596463784758257670164718,2911758289621937579575088451823,148459852016,25962682735907564155164629111148786,4437082994599965164110731022579,36348465030176330186136438178844917,760341120219373510069379499691123885335545539798700279,2504627776457083889428273678758212391047420,180786691213871151963536491380830638333,289791500822561956476607493682885169406,2341300881777161219535163002771723456516351,38944762046103104066176506045403393,149533593858,337644439194159096572332202881644892419,311059879228909325849004238567654428932,244597423605431251003163465779297947910,25962752089563983807211123655053576,904032306555553959086944797447808493758212629883982091,4952060006904763897976056320268,41657524977320113908159717963498964063937754140944,42594189297145527381072347183255826,35374632025900666463176820036079892,249914984625687903935524994637622907158,4912455596463820795857493037335,244587769029903480873579303445681705242,29856974723800339286011030179057949,212692057454238801643915383324452229407,370210605675735188022168430346980233504,44542568424457712653901311507501346,113278777098418822272698911679437475072252835991846,2753282619418823563321563877671,212692057454248473050364196373801210153,23447356888771741744569669006987564,41945152189828673927506035142103341,3424329589804749168920475707445030308054542324329608958339328795054384,2733473160643470340087429075249,30830976061325863755319076650914100,37321971173552990790660860997407029,3268289863133308068728265838902,40242687689799242288995239051301177,364893693692595524530553202105858855228,30830530399284353119650679734309182,2373977959347879584934389398718513078210881,4476666848432088471460024291650,24502874109260193320881697697501508,233962301564917944991317048545599983942,24502874146735860711267074377716039,760345504724263732682749371539756632200796480254185803,5031294213457524220588436394316,3486193907448872446047302979917,220668398984582678007402633110841856336,220668398984575424452448907742681633105,22392612138036380899976930207600978,1481023850745307100354381416260042962178387,26936099741556029352577140663914839,92815524264693592649948533304910950019669862322523,180786690877146625427060612515202601308,25962752089563983933327306921513310,180786690887057403723516010550748516703,362235237938739197499084771006273753441,34401264537855543892709526683783524,42837340469862738669863241236418923,41864517720168846701602688316084589,43162591934802553608735312398389614,5268800961895575607762986799473,5189572799381311270169442849138,43486615319706200879726026239840628,364229079932416571308440481596694270329,366887535923986403054248095717254959482,45110475893359959425771834543509883,45434994447018386152554990564086140,138791063933,138792374654,138790015359,41944676733798531495709248820711808,41944914447302065171209562179834241,5120248157181329974775091892610,139867361667,139865723269,139865788806,42269195287456958222492404841288071,42269433000960491897992718200410504,145237447049,145238626698,359576781709455861038937973864737477003,359576781947169365753277156885713064332,146313744782,362235237701025692784745587985298166159,140937695633,140937761170,140939727251,140939923860,42593713841115384949275560861864341,142013010327,142013206936,142014189977,142014386586,142014452123,42918232394773811676058716882440604,5239090400952726481165407818141,143087669662,143085048223,143084982688,143085179297,143085572514,143086752163,143086948772,143087014309,43242988661935772078342186262139302,144159969703,144158527913,144158724522,144158986667,144160362925,43568240126875587017214257424109998,147384930735,147384471984,147385389489,147384996274,147386044851,147385913780,147387486645,147384340919,148461097400,148458738105,148459786682,148459655611,148459917756,367552149684165356276360816226419544509,149531955646,149534314943,150606156224,150607008193,150606221762,372869061667305019767976044467540922820,42269848960903835281478738002481605,42594367514562262008261894023057862,42918886068220688735045050043634119,43567923175537542188611362084786632,168822665824880815809187060275447239113,168822828084160063169373619486225306058,41863963074673623860926996015354315,43162037289307330768059620097659340,8762595218031459531729805416698317,8762595218031459531729811590746574,43567685481380364176538565123379663,168822178868777292876783065939612930512,44217594224227918884573400583508433,44542112777886345611356556604084690,45515668438861625791706024665813459,44461220852975272587126889360789972,168829968126274669853997254159465648597,44461379309302662587322272380752342,19148456740462739700920826275926487,168831103921424778598484417481879261656,45435014256477161523720047385776601,168831753433968778648032147968334369242,25963197756440607443559670334099931,40242836246231619887554211526119900,32778889669979767178158737272541661,32941148949227127364717948587413982,2363089587490082194938755411020796789330399,26936753373896771997326899487871456,37159692081219635016118158491750881,2537314159353602726922057232732438301053410,36672854840490146402280107889758691,30830976061325863755319075576123876,3169281252668908119266956415461,3169281252668872081673844429286,2614616411533125862831633338855,2852329916837526664636671988200,2733434475017242671953838477801,4437086614293784211702045217258,4437010451524426632295009489387,4437086614293820249297304687084,30830500683885788332523516058833389,3486193907448908483642562449902,30830500677841897104213320446415343,3723878398533908756916214698480,5070913132336882697309108834801,5070913132336882697309109883378,3763492480381300689683561189875,3466384448821147227396076671476,3486156430305742534773857849845,3486193907448908483642564022774,3486193907448908474844321944055,3486193907448908483640414966264,3624840776211147409582806471161,4417277155518394959670354579962,2674044787859293618926168248827,216680227991626147812073671582868935164,4753961791930654664802058637821,4753999269073784576075503768062,4516285764802221305012859179519]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4942971992111172607112800440619726354069065852317620159695947257656336501568636340902536629099708268206708184701584762047783152594363902571706874532521790520773442878388221605766159803610625361446881676389920525081719420310950000815289714513563401161417626986650068715000954392243892680132028942699460912383838281343296505725930449330101664123890899805831694965076302640602434329653291650778153745545876141653463976078057789363423223367341548393554986593590002916958159054864772867895030457767393535953314462954582058696003518111546702363415812848624192636940222539885798641889684015195088983120703516024535150683742954125034618562083291006085250799711830849994112338600985260384974193464027542390001244860260869069485988505860281950177240382234008427415995784436964055519124475514097767587255256286164655955453353645272296946146506134500063917170688131380712476051911683833128127108631230919775164622425383759599135810263163353668338358135266610846584781378033472611778953470896343546463385740390934320971453307699848760996315193047714856164298115465600278946198076113266883295302425815372411611466519137730812194807437595810352869442905929043651715668734803158837183579384101579599398083603658727110572165882283127499315319984987075013156850619127149307258773613829090236848822560641312916397658296092352723619373694887610799241967328047756473779469207024159176938306684163528346308389615768262366040417569604081735384550238272963968298857792079120788812145765896302559122944059785452614971558493003017767463147684234529374297454604890473557984221893243320324980816187290007023667762549213401260565280279760522422744655596964603999008423422704914068538515139641400471196370515036751494379813355713530068023935246458847960063020693721086115983462907822874517530499260130578411452272656341645606882598106743161208219825030714738054427803272413534979948581788059336370806951296400726378363160034139142462787241798360515746433265834494109693360548805806152611207991734100823555413443925094115712674416591828737530796997938279366161450178074837979202483266148201990715467407955275377553157376612457185364836191347173685840281431621121499081411517174294789025778232316169378328973965686480288888918499986021054412660591700273593542639636266650009008694903162368522879444789341504005146380899530540576294688291568301501461670169949548383336203368302080196017645657162671789015094745481723475121329927905357238964626907281053294031860758051577878200640087040439445594079914513697200200729647086153464698532267752479807538060239798230121568640602216283904044792793991774831238473227478465280187080844575478078724812168759640719368895501427167840062357594023429651032841294896304531153405741894615234126477732699392099492583921038143695488391631707620527113566747472747035451959876244430084399604536331487689448993612253791178441928994398236438619075533676698051870026370766256601698327122355611551927188380859713546559817677565955562571556136738146621169967280110520916221472249357741600252084202945555014802593352850654293342599453122220335120341781800646764234820307854596724215963878158109211403662295134715610278441587601695619678035447722211586776603171545652037802136640068503070375904227878996383924657075628638731887340369436240607409632673610900842262868220308735287606369383243952417009816477124775838914175407162751608906061086927719731282188008112732711058283016004733071779988279878756624951016158132649917457594127481494517593747123525988269888873396113629006875833527155489612725604987952654254555618574277339111368337021398402744592449678945664904198653456938488460842251311418949810936627132171391867748951726166624328440418784148674333153782819830469478125457212145695671892641019285227589110284020089909281275154852667126349005928824180808030192980581462697055027527092423780347997369650468079054740796196784394512300241247212375067813046533233376056315542641087208825302779925097436312076677042817806090851963516483224929865149227245947258953165260833060979124254069982836333778474836365786141134572271671882845112657099387305307097988502098747744947160348532349384859986938588855439983448580746397411255521008401096545576195851195709167796220178229259232783656471288130010593792488645788680548576442628052751663522442080159470)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4516285765982939033117443494400,4516285765982939033116906623489,4912455596463784758257938600450,3941850147122770305940413682179,3307908780684068547398021353988,3307889435804919377075756274181,3406927058127680724413459468808,3466384448673483194015612342793,4991683760158784831759117455882,4991683760158820860556136419851,4952064842608042356492755145228,3446574989898129970780940669453,3347527697054273456135469601294,5031297842006212819711761977871,3446541139975180761164048896528,4991675297235325671585865273873,4991683760158820886948710453778,4991683760158820886944415486483,4991683760158820886948711502356,3565412399737351657696087249429,4516285765982812925730270482966,4516285765982939033117445460503,4516266421989107470946063880728,3288099321908733349558586053146,3288099321908679299764377227803,4555904681762703998716461060637,4555904683533645479585176228382,215350837716757361802056450171237143071,4753999269073820613670764810784,4753999269073820613670763237921,4912455596463820795851050586658,4912437462133768681051288769059,4952064843050818288247933375012,4971874301383395579727426818598,3446574990340905884941785371175,4595523598870706597417238139432,4595504256057592763350442840617,4595523601084369933857033032234,3090043418600422822463457202731,4437086614293820240499064181292,4437086614293820249297305211437,4437086614293820249295157203502,3169281252668908119269104423471,3307908780684086572791647113776,3307908780684086572792722690609,4555904683533591429792578015794,4555904683533645479586786841139,3248461060364195340917863092789,4476647504438383016675817689656,3486193907448908468247252177465,25962603507745050016945417319617082,26936159182022499016046890506031675,281816538773338265745710202053815702076,29856974723800339592255804840251965,305740695368295163999969028906449015358,25962722379003041012127721604518463,25962722369331634563314672255537728,4555904684271605314527447880257,26936277996459205673996728802873923,26936278003712760627722096963097156,40891843652658051479112226904379973,40891873368057206489992163032306246,40891873368057206489992155247579719,28558900523671823896985485186175560,30506011840789484866328297576567369,244597423605431251003163463579737821770,28559851265248772581947881634042443,92815524346369336322367099836121172859620509553228,181245115454917082018488752111769658049384592708173,281815564653163333776490271034513297998,270518505991866497554382900825954390610,2308633109533045621389528261846635585475155,220660853759855111717377115745044271701,3288206918668078472369946366552,30830976061325863755319075576910426,252563705030931376126233574522846286428,51025628830409587632327891578856044060578544778121425020981854,2945652996332086832664116297946428484817504,6228714456837420162823453466261041760933744854430121923170,7293363318422524365229312173219874303501574925255145066969690182783590,2983764622806425916698300376969265524183656,354247131342993247830427383323773178474,36997244631460116396829827500610157,37321812696675042628810070742700655,11770942771933746296432997688884831961569813430539111535220,372203474579307724337596985681841820278,3479275619725248328983523385117586881175982712,18912333322331181515754800965945748105815396988,38944762046103104066194100110496381,38944762012252443301271329315492478,38944762012252443301271329313919615,2874788520043643710325391624171279861748352,24442999813296436505318398341138542799347356291,27098388731365660535821866190967428,4282233127266247505560042566729314347337978501,40242836246231324721562065900442248,25962752094399687247816819930993289,25962752094399687247816819124769418,25962752094407951443202838046872203,44461379309302662587322265934926476,2983764625646537728249396515536126483567246,3424329589804553009491244873540470740817804855769896495523575317336721,5229211064615864705471965237906,25962752094399687139712835882324628,26773880095735248403402004212552341,30830530399283615249887734573470358,92815479592420474368017054508258833668031429677723,92815613369661100180999679143036698266698789098140,92815524264696251105940103136656757633790423011998,38944762046106646003185838929744543,26936159168723281982628836965651106,309066117869629057868593305574084383395,10544838505996790878585371873455051089480949450164382470821,281815159004980933183323050757386932902,26936109645077081523396694264648359,26936109651121710621469840138179240,26611383109028836191610010159289002,8141604095638547892120304075643675190909192072249525736112,3211666673355196804509224523548354820213674674,5620408538847735341439116704470729969573630644,2068999877609126981555367684919829447742133,61873882743110768079272927116355900239228074247995471080002231,26854563988681688700292493863916216,40891873368057206489985562741314233,22068687921332918247471179847045818,4728248030571272513877362856824835262816522940,26286993318060046824709804441834174,204715715834672574343773432228915319487,204715715834739065411426189423200572097,174443973988401363246565036099699655027577094983116954663274222274,4516285765982921018718397141700,3288099320875715681430851162821,43486476661956663344217073532375750,24989711445502495691966087917867719,28558900489821163132080306577183432,28558900489821015504077924302557897,41216391921715633288841700593537739,34238985495089327422093531833012940,37159860451945310204367207345001166,285803329859305104825625751834766807759,28558900523671823842948886727496401,3005542694857550762757587873009091034944211,92815613478567410360157761855444102863691320333013,281815159004974888111430989679873495766,38944732330706457938591391767597783,36997581374121130480728698708562648,25962752021863400093087530986476252,4991680133381362016668612301534,4728248039213607473803321072649480717419746015,751327671079381300143742187551609514912241527158018785,281815159173344405303593612030386639586,6228801275881620815416951689131142055599064097208955507428,36997412994932236667391094057833190,35957838158070603951602345933139628638858858880046782633808616,206045106109607850535945643300588557034,40891873368057206490011954241606380,269408099156990343750078204944663368059641247310123757,3666789717468756055520180534594975302442822852179804280407148453794545,7405832655303098032860191661111268814701209764465127920371,37321971167507623768772758745551604,40891873363221060201412510434497270,110287305135085601640634497356038029371774640679143741700641527,496689868601699380002041829473971204168356231764651085804480302825952391729913,212690516020829156466243086382749717242,28558900518836120564490371102413563,28558900489820572764194761377583868,4516285765835455165716335203070,30506011840789484884347094132560639,3723878398533350242383841366785,41216391921713714629284258033079043,41216391921714895220887385137386245,25962752021863252519134941309997831,51026217428438842350402661635434631818766143537181742048678664,134470283546630348015702813886870229444198434116364,1677031148742631301095789977472634523882254,29856974723799896564157659196330768,34401432955729326045929113350574866,2308629781919647840567095672794138992186132,107672989922924603427946649144337168615704443799778809363174167,180786690877146625427060645501893612312,180786690857339584945564070951157764889,36348613611995263976402144514282267,927979741990246994051872657329476851238452351249617692,22068687851214777970012093631697693,200727545010072261828227523482348884767,40242836246230734317731287641002785,28558900489821163060005120084579106,348928272010818129802198241841128772388,38944762012251852897356984680977189,116932263533857540553692416912386727294233739727658,25962128096456232452716146101064491,30830530399283615051696364278158125,341258444614200919313745958197302217302307576102359855,40242836246231324307301269463536432,3049094187148236516265884678856758157972273,40242806545342526317200218160272179,40891804034950016725963358953182004,40242836260739172444787531461333813,40242806545342526317202417183527734,204715715527663444600999124053932512055,40242836246231324307288075592307512,88431287059663199562113333663126607758584455467833,156864157617870762744337563727712850749,2989209138729811890613515496896480644371263,28558870798603771284565122683507520,271182714529760371142984030935738749765,353583896776798888393265819896591225671,11683460271360928952060639893885770,28558870779259482215012583921947467,52093929536524157817679,760346967697946270602603762683033794519740114804872016,2337505251030925999026462626643,28558593474646053191757860645671765,3486175773561578226605655364440,377178135908714151525500190122170624356100795231703898,289791500535351403848500148974770361180,2814898825899734948486219871193763530478429,26449272401930184010181749831209822,236968727547448260767086522290024252662352056466834517009813836643,289791500574969112473386983034631885669,289791500535351403996074101564446774119,22068687926168621525962682699879272,281816538773338266188432064228407645033,180786690877151461277913056608269046635,29856905399158139809180375334785900,36348613544294975266037752501408621,285803329829580036330057194135986017135,36347989618887069809970807240135537,121319087369427989526499044688662689905019254313843,40891873363220765341772897511543668,7401203105091127035158382414865147307654759878923066517983881218757496,36348583901434321181318742463746938,29856945013239396436858044321010555,903467175914444207197719948395321290676316356553928366096687305598,36997502125406139395156257620661121,200727545634048443732645679314963469187,29856974723800339790475767806694276,7400923369115981050262534844500032091759692650620798788935593362396042,36348613544293647100473241506714507,993845963730354090201080174089524756296421469681980300,12163225700840232273124575825084766439910154088252062307220,36997502145959059028320866741261205,40242687689799242252957645939315607,30506011845625926573000522282570649,281815159173355285635898075109173498779,383589347558313414523857247619236953144710258435346368362185306039163211223968,281816538773349146078086733716388058017,329668746621658110463587248389175546788,36348613544293647100473243922863014,2308629782974481707271758689410057663419303,281811264703101614960239757234191733672,92814810542832622876906183526533030314785837618090,30830530399283615249872344632398765,30505942512520507894607366003102639,212690515951494842859704873955001111472,329669314529122173022133540928552866737,353584464694173729691511836379152716723,3763488853013491957046961410996,418008983130462545034237757256473426038499925034154290285471699893,26936109645077081469344695127151542,353584464743682867896637870471059149751,168093117060717443690197038956795666505882535039928,281816538684202956582425836142583878585,281816538377193826839723596556755276731,3005542694289365972313261200416700790412221,27098388727737259745465289083917247,289791500624483086086589599843102626753,252563705030939839788697532302248219586,2700778631159290431109806842722149849273288,289792230989307687936742755783931466697,35375028196935940409237765856302028,12163153803728328577565910284213938512085850501961129137103,1644360053834154618443012178489415758812113,40242836246231619959664587495085010,40891804032533788688447365806035924,24503042582760059558288850816504789,309730732342969082876227689542533977046,3288119872614595078127415235547,40242836260739172552926703639761884,5715926698200338670644594747298715503317119386968756673237875554522080,26936099727048771907200412662764514,4437086614293820233901189403619,180789044280397931634582743388680098789,372202663164052316589805480618274984935,1484762177390065355692633735132702127710225090649428968,249905248999747460172139049569671025641,40242836246230733993472114470327274,40891873363220765341737700790408172,57868744179562830861597193530148325863003932300853175597429772981887112174,180786690887050145888953636101090939888,4555904683533627465186666746866,3054543353178632075598483421523380140970996,112696927563763376215771631435142730951854603725445109483049974,1341088528850547207576482719799430839476078809672061945,348267877318712142683245419468543038459,3307908780684068547398826660861,92816282577145287078887161999325312721092813460479]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 31524894522438114438669981890138749428794489037021053010860313944399972017507407283852934811585135932556100483257821869933429224305847154057742172763113577490045458967944490908727877936187873439569610478216896088546835778990180346386289721212407841267733102448477596140126117115827744267296985870039468237818959395120435589451112964131704227916800878574652370480715842485101829381371415479213576079489289778836457740746991548668438090534815330195856773673802829063538673708507465467138476350909011090584550374397430357198896925698755408891858445235365053734072999791857762121552379395087625442137591844035407004325209632408706849247813862061455092284588021663913973702503282394768511848372045585430374672125671496201865952605089312002973199165478994947939884262124579944625894441775408904459019577833221080414403401302773010462437640868299222922225449763729755420983897830294447563260626673042479601594058536084675897344490152684658920994606280796203902029150649755558321846548466341463485859009555523196808203905656095134205010234869280634483201203322218950648409063580127622881214574670075160776756368845956877183368459510889779067281347264407323643542169932929542931623849183423273424086030990734510696511996334494027032661874588978883039574645421918514949143433361371085740069671606824465341676209514599319231502440781711767517035391007020113133333963066521666309745130729129259663771932374103450502498954178330215597805037096302246887091424239478790696796882782530085905075904452770098470615489609763591589892111448927004802955093836524206615597931607714693644954256619461784902025908655957211312671393959842961341305027416078766420790740688649781531161626376816459299744813876172702057671296015347827859422733956378983011445924623816960795374322181883830956133753570721675111762960559754715997635560652808610514391996899157784558529376322251562310966501404255538223291349675391071123541345706095629443444599931217466208100062872836358366429270218072796628501571365991759509993169716633478412572282293360465551051137921937192128276757644020025968946252038756270573159545467658488525229019590811094109371683341199779809577343935184700493780921076875831843840076275682543073919001950391727759405194587659240462216211707023971374287657287106233572997995906886211616853306652964161730195567451294702479323489446185183952059609292020289596833276761509925246143142857361965565496206242763127916113228004478009130311424292739571538204798712676295898361995899211563925648418074225609934951371596321385623788342439577160048489202824694196267003280389111931988165607790926744576746229432823297980541527163391850921186769713081216486524771426209466376477888742516298217741171112472014137855709689394577414223574625777368464810206965038851204390715459887910168729744653694697537806157093482325828261780492912553603099198764494201941873044445281179445764693782241206245781298319301087657769707037336659587313408850869340046867052291850305801580322191026357878928072201623025374196428684448066893357268412853856553844719576104582874794776069500592011222082355589469709184515674471021785908899555517065872939388800208687386929771529766178173133961645211788607538183779530796375056579006760102016084151597434933683954116197084401906663651533512554838500641431153793533504505586265871546912509045472168958004067915156098027898164107349733486174650777246983933395475648035367139172036718531337810040529046690832933060879160156794134759119756202685129507038208967372516142813203793738280178005488532058150452310159858538502394963095801819713586629807906580680861502554088420235637433968219205948318920086184291228528959195708440635095717010564874899667620321480408042286643165758988805857525083920722245438420393216401113679940012615939332076939453405014018783201621150857538530074688894420549713927033955414949710921805797768768016341558574509414371771258009905681681327962632747140519660436560703109783723445461257459723393319795456447264152605687507522892927625148475096179606269742947396626429941664375059539608712575481934173802332008372595895797601955993099703868362451066153284022554725158)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2308629782568744379888528384419723834823681,2308629782568744379888528690664498496017413,212690515951494842859830994535776785414,281816538684202956582497904731738084360,354245183993957793293813470082250150924,5001584855536527631577253876764,25962128092829455029901055595910175,28558900489821015504066916299674657,34401432955729326045929121403638824,521084514452082658616742959,12849400487547639680165999342751709404168841575841646580784,162184233775764140360870569237741704244,25152079700950013273931205525050421,2308629783948037364619671061099467362276406,4437082995780556760637812773944,337644682622688420911333418336500749369,180789044280474099126541025832138445882,36348613544294680064089377620137020,28315135193648142646317009315632189,4912455596463784705472788206655,22068687851210498055109441380160578,40891804031323239249105077483082820,181246186805370930926867942350519935138283427992648,36348465030176330186136438178616394,334986226591504509679208982508139222091,329669314529122173021809283954405446733,271179956122054274515806374113321948239,92814899745814746227414344043759230028948877284434,6228702488966244324884130770299405493783390393158216914003,36348613544294975410161736666747989,3486190280671449630956797826137,26286993318060046896767398479762522,289791500822568000662839593871653606491,34401264526974473574284728154100830,40891873363218994328232227413595231,4991683760158820860555331114081,281815158975264327168581900466495165543,40891873368057206489992154441356392,24503517952944069847036332861756523,3169272790188170816862733472879,289792230989302851790598324310127547504,181245382982185712364823453995543567649419900130418,33103031856013376667005101714084979,27748455833809861944499745350947957,281811021314183953288591506789509633142,3169243775968373949579543352442,281815158975264327168581929058360890492,4991680133381109799686920508542,2896650335486922270927977336381814061732991,6228801276978639269256289912061954648081322982612028822657,271180767418438420582623331999615292546,13738239170499229752547090527140335941158605955,25962722379007763540757770020623493,351586728002387961548005855961689461895,51026217449394218335846633311277108546785421532769620854772875,30830530399281401352353118770599054,38944762012251852807282781030683791,6794577987854740831413374264273098843541893816443281488652557768987794,51026217428439573146002499201679733773992767201514925554865299,33103002145452433817909320525550741,4912451970867007552095396336791,3486156430010504537808870347928,4753995645838190659735691203737,3486193907448872446047034545308,26611640624736704462556298437989533,36348465030176330186129841108849822,36348544277686380020871756803511455,3005542694289365978359956351844898689717410,26936109651121710621469832621757605,271182714648602611815201425556213863590,22068687892318255800852101250421932,305743048296170241419773709269246284979,271182714549567408672370972777689912501,4536115777825355249546074100918,19148456740462739592814643741037753,21905774902143333542426947486848186,23853123972656866553195402505589948,36672854840491326993900825301062847,3288105366537777359709937374402,3169277632975053047279622984900,3644646608061449760358647895242,4437010451524300507314308256971,3169277634155644652601455580364,4437086614293658086721343984845,4912451969686361943163406816462,3644650234838854558846250685647,36672854840491326993900826643240144,5159836853209985630387390551249,29856905399158139755075597758928083,29856974723800044120025480812860628,3486193907448854431648526537941,5199430377267353556949168985302,5546266388730122256313482351832,5427395123654208079483262866649,5397655544949697129464526443738,5556111869978225804651614344411,5318272621038750063339484910815,4991680133381109799695511459043,3486193907448872443848012633316,3486190280671323510374143104229,92815791955315706860669404624393701683093110199526,281815159173355285193176217340144260327,4516296646167723597784045884648,36348613544294975211994556972963049,24502874146737336648951355551454442,4991683760158784763576779052268,281815889340101016653311479441190556909,25962752094399687139728229582410990,4912447133983047440458673820912,34400957528725801118401359754040562,20609344901607516924808611812545779,20608176083081965570449878471054580,20609126968539388409911774189393141,20608176085500112393617511238833398,92815613549351460159653088423135823519259230672119,92815613549338165932336335350618446767886352454904,180786690887050145741343654714395563257,249905005610828592083842740472088532219,180786690877146625427060645501893743868,16414829489969284127477428128339126327112668414,163707095806951563424863613256323665909027014186239,13756440327261171769061206402216927715611062582588363511041,1484759985806680734566151157740958848232116842340291842,16414992826172372935346372078371774988754130179,890303139455874556302406265699156764120449448939545356749927355653,1287211731689061386545984753071077159515751818330379526,993848156205877428237179536917616913653569662451258631,6228801275882200743690446835974732230513429291060546180360,41657524977319448158416254658033963592196535981321,110282352043636777697210329028694106458775742870877256352535818,32886730854124797821054468377034102546341315056907,923179082629305999659778346692471475205509451836055863107735786765,32887310717063413337113088666322112093838343509262,904032306555553959089378864881746533872071292051985680,904032306555553959086863776766251526758219632680899857,447606166683197760683615782468577704922341420401486074406953391379,528338069369770433664980246,513830959534394883568506135,55635704398676391728408,330041766593454182076880153,27422946905149825990960749471700250,26773830569670458128924066040616219,26773830569670458164952863059580188,8762595218031459423623622881809693,8762981469831269181649889574098206,42512980422099431470921939364713759,41945072953197184699051416328705312,42918628614172464879400884390434081,41863883893659806767287302736680226,43161958108293513674419926818985251,43567606300366547082898871844705572,1383058422690816199048398107151565886264614,3169281252668782003083959244072,4728297049178066305686955455784187424462181673,4728297049179121278206568344148675895746467114,7401203105091127035170439803373127256729702591886843460759689123599659,1604372926958157698836743419768482128931013011853153581,862311481966456641026256861575338835238032302225819112693119128879,37159692092102476203906832300873008,28558900509164714061631926932870449,21905774932368840270103697900541237,2221506863867792269269239825649769678378294,26773880087272767395863820668867895,40242836246231619833440647257560377,26936159162678652884555691091957051,25962128096456084878763556424652092,33103021952493062383989320865027390,7400923368311874444130947682148069873942847319894914671642845723759942,307104498373771494882153800,281815159450642974103518793608595772747,7563155343275210336960400138174705560719339478105752568430929575679308,40242836246231324613532849448195406,307102727558389216710104399,271180036964461581656322210144965104977,36997581365657911747542756737946964,22554891214652225171886366141912405,180786690887057399443330880924664698198,30506011840789780536695018732918103,249905249039367590486344511326086927705,26043881732822559079732126999647578,94768239964,307098595055344753263908190,36835133924360283479665671080613215,40891873368057206489985558176896352,40242806545342526425350395924059489,2896563935017990779398043879188531699062114,13045727517036719166927110706241671148081301497456006075747,307098004867629581708170596,307100366086913007689274725,307102727270154442511881574,307100366303112178082125159,307099775971259828217976168,307100366302975838640280937,307099775863050291858773354,307104498445846681106126187,307100366303098983942591852,307100366303090187849569645,307102727774482833986688366,307104498661913910103643503,307102727270141248372348272,307100366086899813549741425,307099775791080658751067506,305743048296184749415052800357401236852,4595523598870706588606110537077,4595504256057592754539315238262,4595523601084369933840924710263,35421459800942293980536,307092691016236518150116729,307092691304484486487872890,307098004687353655218017659,305743048296184748529609084819342759292,305743048296184749415160886748458128765,307102137334557287205180798,307102137442643678262072703,36672844918835354475021980060259712,36672854840489556052283616873846145,307096824095715345620669826,307100956238586188086515075,307100956454758970200298884,2613538739745701888620248441083411248321926,2504647050749909539917166516024346542511495,305743048296190794782110708444204242312,2700649695394632506617550450498360368829833,11770942771935039788655173220453081543785764224858846565770,319035328422428814844518722590063596939,2482868981214209553226515908608379830277516,303084592264994792521082999766599996813,3005542694857550739783865175578043629311374,2700651025677343301486909396623889470461327,2700649695394632506616665006782822310352272,168831104307700759727837183830066075025,11280538138740613383574370251517545431672831829928357270930,92815524346369336078631532366491218702825454736787,372204448045827342873087135775726114196,305743048296184749267478847767724823957,2700651025677343301484253065477275295028630,11330112618615248299582991630437762850043106712,2504647051642345467208851004781336669328793,2482868981214209567732592672272606663415194,1439800540796144672116773785118637624886738114880869787,337644520363411592435929861687341356444,2613537409462743494864913507544896819828125,303084592264995999675852910796560799135,2482868980565172445908628572682811599099296,2308629782568754283409138409844452216804769,2482868979834847243853173791104779654927778,42918341380648032265797240302507428,281815159004974887521045105129060308391,1481004571746467187767210688394810408146344,36348613616830967416990247798216105,25962752089563983915312908680467882,281811021304280432974074240026029594027,4516285767311230720409042425260,2700649695394573055267944451334757364929965,3288119873500074831258585699759,350923493198474048044319940170211464625,30830500683885788332490530710001074,26936278024267008336379222115620275,4516285765540217175348414256565,30830500683885788332508126117270968,30830500683885788332508122896045497,3169272794910591327533938546107,28558900518838481963915583155082684,66696020751470984332238641286424865389959195665997090630243773,13462201165874805119458173988412908959428935806035683579326,171007021723901699623943275811711212730661265085887,36997412991305459208547197675345344,30830530399284353119635293014463937,40242687687381390649757184340432323,1287202231928277182200142455520274339261030427176408518,4912451969686127687807693788616,249904681032853811771417635951189071308,890309567208051600302838048880204976210227687218218286399183263182,29856974723799896546138862640338384,2482868979834837334287196221378806667417041,36348465030176330060011458282919379,303084592265006881779170916730778555862,94768633303,38944762046103104012139896580642264,4437082992238781898485578634713,2482868979834837333078270708015549223671259,40242806535669791468611287131788764,244587769029901063021976166756831958493,26773998929515800940641452321510878,271180036964486970131641859677476361695,2069001871613459173593639282693170227156448,21905774902142890748511584419681761,3496097431895658550305350358498,25962722369331634455210688206869987,245256683492843125474923215834355013092,671447015986983638459108892876639127998988079612991856273020163558,110287305135085601640634493367785817597994180735621033240172007,1921986594551649649267268345641602916652522,2482868979834847236598584684810774732215789,329669152349084385622141144489129285104,33103358707245695955364507380618737,102284826098,40242766921588977184368063338157555,337644520363417637064811762051101103605,6670228798411354295501745248249089763760267745608138331638,36348613582981044431769426878961143,28558870808275177769400370908370424,6228819238102832830536411898198665575206750208203872376313,366309541181893057318065660,3644646608061215570974169535998,168829806045311986642802978378218903039]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 12928893926580253160791088034295666765759309045139061819686989119298477674635147792825164102978415424467634328334849894106716395528115203722145913958356520362730025584844441612275114320531629506684437463562592911582289604929524287680775369763385928064939955351476565552571872815466709530556644189827412254553126837289188988964728707580363934885331713608674377833193439216442694921617542944535105988971754504058025304102685156955112336581574606670297628144944446896765002578303457559764672816542550816888217099440766532188073991840419994175003656054246690323300571578751467767364951952053022507738930668849751003607077800097172875772426782374135368468680895823349053337414205808593847938225141092124843187279057444203185076799226135666363768899339546558250533791337857285625192221676879698350439699692778260335983808267315949840890621129980717568842390793424873695308801445930715971942194157594521967984544943973543143132971175866521179633321347947108905201500022627442757711167139543551001654579990969133260458957033414281540827387528187033035148821284381388133412200899115332437433868371751777199366876992101576359164262693710758909331391745408170502360035482038689482930502551545223648886805217509693966554854111499500631171707232050514539302679001715951532763113345585367744366289995475827292336273111000785096714912499479751225946623104194824850183559110624465327604958411329347907794978868982154293487852135466379404978956938334053399236598817158759721175168116179254214385221005410962683964063451808492908719401953028053093057998163475278607487387464501522832225429476919091197823863724630382221175148296914074104392903567270653808241508677967631384941168450118595587147795215010695342908350004377389792481620168945440965360954022963335303225400695173869788545853120649183652209391900363487637355355716640893627140922995887076911881084074535426242389813005736965702985081969788631783032502630684894684159280369173172966590392345094507034157812286399154531426547651223947979290829177064311747100973312716120977106310322302900903011858553291878751146017356638638621683373704949519789012545545281994774394193978679727994023127457271361185867965635798497916733534904586073298973199367328591676692624140211651056965618298765298690623307025789284218863313021680998270794135465061987464475667770167297357908185486208520912667763828058855301619980983484337003636810571827278662573357353028345363230672112864189247086910762294963378033619755223655847889167283060163468297866400432283720319143634808085887325567505399860545820882300106571789488983568373358883824952172129318606458900791999921127219239420941167887248285618953472907306927432003178313109390671449238495642392289398070292640051223337731854676561403444245828890378158579927771615027430701111185091023266664349794135009641472129896503637893323602756857676408009906086334217273629925655231947701711530668879821331073521150068045890168829797451222412166341702263469228704273892735850458529051365387712926174091752293290686259281111933499983295664779698462432054774651706124593386206806528545040732177377659399364189234193741391203580026157203135831063383251534704205852795359704880866843307880955172061276189778126365466777307435100295845242708845989035410071167740845853945040500091327921269617781954782833954810080248957761590708691494167847386951858567363545580841817076516530607177524058737855213919567123121143441862988277059302851506714227442070256721151476407312880725279827363342643502239875005715472995800749568882461712347489726880139917221873929698757380576947180371124576631239098255301121196633930320101923145715581476438329685730050519097663484246464764040883511878954701773387938642199210938732606826628823741946035967808669388532158730326418799430020716654711070060271032474427960441554209777375279801621338211304291173881225674958057222989702462864562760858680584993353198062733236789197721149935523262348730610434952852326584135332258681621797928564086052174747431823512405892899944741122930881826186902316497535831015921456799182557407355179987828930492985453021205362236591486200364136957796084775073025333927858339389270718238733704597473652731545969979135575040631280754746859939941701261161004418007965115939132329898777852767742436591010940385648286045600381041573369912796820822330391677895943404167578066568840945879874277190030289017182989035931737867862134909509243110305059249234839276357844)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [20609265639590651898085404767032832,20609265654098647177176492921984513,20609265654097761733460954863506946,20609265654098647285262883978876419,168830211802448826729405326532506195460,20609265660144014235084579724989957,1436881192078430246597674869455072546332873485742151174,1370957967671386056936131691269840238911890657045255687,20609265654098499603223903245571592,168831104238376118413894083522633012745,2613538739745424582797893724418202455643659,5546274849882225553863759468052,1137491850117456723100088906381688547413559901971453464,289791906470760073696248072816679327257,34400878286054996354726196572100123,40288013329350044784156,11419359170177009375143014542651196351712761377,175756901930863677824245658732341907297751578973736,1383058424394796122671637311369066266924587,13756440321049165427664894078783848797467043020097614779955,170161792686515289028049539732460672567,13462201177202424188585989502145433753684914613392578123322,2297891170954439507351533884993,112692759110034763183430806311465660124659391993908083299718725,3763604910482614933174003078726,36997412991305311526497230684722759,2482868980565172445908628860950571146155592,44715231907040337172058,134470283181828375004387653761901063521800435570267,92815613549351460159653094471306768512151376041564,3733735970368301969457898133086,2989209139297966947523619344821983505225312,405300585307966140293419944378638661122421477553595091433262713639646581233372,1341088528181432290164463485619342444625044784584857345,190364379786527528689797573576860951731489330009875,3557364593600882192802178847968424793544752664054176938138922985731931947629745942,225985959915726991514644381635132921623,1341027145692483746135316924288351120241037999672137535,1353055303008051119527581020855715185626376378377836361,2613537409462743491235183975158671791757130,829419474954409802416448413734490844494884033455875334750359263098,11770930725506812855899134660351713696553201070759673763711,51025972202206231585667396111043496654803101878648848073889674,2613537408164639574504195547822571764717451,1370957968340419301928765411207717895259128786869163940,15421794621534581050948195661671650014370640271864963693274513188932195161144861759397,3060325610301572770359120304039,18824324433768419273541641257097128,1592493111791246718217807606871770631120832562083698601,45600675622578395649965,2308629783948037367038113050142697527187374,4697654129618955537429129708777348766069937646722302349254110869017497327587310692453699838380991763317004228,7441682517603502635341460436506511037973155530616602012577182580611015,1383057094192898005207434021762363069700041,44461577443790872061713877715687370,281815159173334733749390673818695243724,3666789717468756094434123576187937580101057346265563941957337402677197,307096675242714070003259342,890303139455925442501485507650198052129695440408479961390165268432,22123733202349445452019761459143943218176333777,11419364614029373527758063242436348559315310547,42188184505795003966374198772864980,3379645447638104655255217797721397572816485720731546050727427981700064713936476121,37930559479656249825243,36348544258338844324355649970378716,37970849813664483375029323817424862,271180037251692689122488069902327093215,6039449353634218009664827716114492333960361720288156202151279192348652,1825311564965837201754836928884925104025305370408498593089611163371116312019309221703008393215]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 137893107044602504273402419012335997795727118423689452079843281888005812723895789437730237587242128195370909170165280735804221180837550804882510076649741812470714172655095342584652718672674513949816921946510758870437335023340494225194303983317627162786600344262056901758871115620361914400873088692731110788636990340985567805678522013193277779479745687932069920804047824149690428299341748817876520087749528935666872745058167471556873621858652563086301275174789026948871855118617042911213217310594998821626019794192069642441600958804389253473631130736010524323376295852896221857265426033429250731983297518776287273323219305548837589523366850957053344014143111633488562041546189985710219543960227619266550267980356632441425391088911707630250429859794194128584778905792246258088881558396775061730437289369629844358069477600162913378168697087274314645072043733923410280497720688901834570463655858661768938513890202404525419085973916794516440186187434547936910957315676426356755029090811497304236750166425748765532554182976548456846371086717048732414544366235390392683871138701856775500182264297783770670160289638212230343586059357549951573294374201977216758218789142062167524366351227814636789082978952620924381397001115392537686176941150288767260836260052022458800832271089938545443991853082320983940529035624459980801350186924170777633386877755876712991399943810461823314133841532904128417053539521952643939037599186616248553773827207626751656101634560757387564067806674287884584252950913268644764163315046324823987672576569276441599435616883247300990273715550337430999889977017247249395363250139096793622803720385261500360881823174980167009616229517505973211462202720597442530537854419763461485490267741446352520340564734257257059444000871431254239517860032985876070540600697736292704265891879640558211366224214865680313905191823512058549928460372824238286806820877892968172695063514574433696524004026614352413765710218402868707148716896309213624865393065634636799088107805270470696352608984077224983520915146558878069099920541725285813093003322573108703768626020176380986213539825417383934549799296990168482785388258189265069603325655826494832886219174950769785674987919261506856601694085948811322024519634924406234005516652790816272107875499938626359741180134632086514729263073051366292466017229621621003516944173460517968542790197258813147432024531174385165305452311953496000875742211598929665153559861122143306783745315161722608780943200954625822759826652173865258678690185330149528684655461160192000846663519543018518117295512103903046727252399250088703002174514173775679879450144054304381409867061021030405868283108506078240164922861431843564956710512159178439721208568102590091763606280977192173221702994100677664831483328124888417999641604562721498338161634731730668639409570255191928564553614819221621567216222938732075348562355642174702501485918535702646336046347502388347562669903803326094166984099565446351738449470860234709212559205882011345560340647228104662319438613825060903981561086769916783229896831699387992107524666077385759748466609402577096053489934122698901242771831402022653100456838442053191187508289095467946702)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [310731423478581585656944718,2439312836300831831969594667095660840229088,1034939117892732823195694131521469432304823074864939993217435953634742240522664886224344422647,2983764625646537625490406682335682154567928,903467175914444204639646024604133438895344885461103893394369026298,126335341539611287969367618860414156917724285107117784570769685703577596312103867805440253,12163225700840544483585937144381714395999400986199918385407,2482868979834847236598584991055549393410304,40242806535670381890522439967316225,18912333322331019187153329552600999529664485634,6039735675043121258177237581257567863383022990802980810218112026941702,20339662683471601489899243913115308686857083144,107677697782156332955455546982673157297491663838976164132886799,204715715834702797636837746145348458768,27098418441924980053435779555825938,20609394405902195605414496171596054,168828669438000666394515975002011506968,140912771868636766658803033198345427227,1377628529330326676726787055228661432883485,3773350051625434138254670108959,23366871025121762678820335533168929,350926332983410195683655685715863607587,2613537408164619751747531308733595598068005,206045106079863440555609041424758806823,26044713632156326664020482336889130,29938936276057447385418354583804204,1383075706305931883941663034369009574877487,92003431775233025965426823003030048837588182925086700915300659,7401395629124750458045585019852919378348964516214245552432808478382389,1685199085051895914015898220603048354278323534860921597487499572255038,281815158975263118242762285837320460607,281815159173340778378560815558554818880,12555640278159518194968642094876280832049114029972255021379,285800165773683075890510620397005117767,34401353679209778997006357381781834,114098477432,18957016480498170006668553719275973599451027835,168831509698358988349511462409014090112,2482868979834847246269991547972582791059843,20609315177740862779378760917064070,33184537840285937331211439871826312,374189365104777905589210038617256006048644514963364238,110287305135085602131294448531291299569345279060956103693441424,568963797081648120675066723649983880745509314404784616332728549248144945263565318047648233478827597207955,310731423766882330552965524,168826073289571400750814541487950698902,791538718141802983961564964991603384294139230650011749673270122905,110282352028671000930925548928062170819755100399805380838037919,2248360270018290800717692246439,1747827161107776361942944183428593639528872,20608195960244572039478378723547561,11206367727893339629728934024782374753935365949577947912621,348932491296809660466281005539713423791,11329900247191800456070814421798550008932899248,18957016480498169937351174667185819254333053363,91601697279135516486041144354521637331814007249576047248021979,38182514079275920626238644927181180501914133784636280580457459086906861448120951743212581092021664195063111064058,21410098447684564946845087750913053452140550655]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 76038722831231262701631467472346913229390189285473124172362498645899936049146362248783769808381477709405658279265506619566108679760482253405315556577627809202112175308795094967238475222422450171779723542148440895026090863652376400154777642407623845498330004978523227455916098043791267171883392408654713717009012752317738370489677255773274294679756040090435527102816507336626008922900862040799216111989217095736093657441177924122301751732774335765358536451697199833790497751795323477145112114356036182058153959739583963481650992879315721339646381563122633979776360839207091759001545487592277271026090641622463940181044289387207532033283289781096047500466643993130351295174393736630721914735571111768184365053411205111685544489952431644102103128562938227891760871126653341703003390692899152321812682244660760562858982007880599444283654383899240844898443281043586546551794317865539102494667309167789255101587966466819029531681443562724286039752895179723027841808714945464928196055080712718463517142039679760590009463158797529664179415654554925194142402201909919273919662041304634721173424071570366886383034258690952760164093638808644873459717719584862244581692578135373594582893445895478911224234579241505279705779662666595850889384820843770009601927966931374085215064582639418048258222044141978024152045834623574051887590023664027245174212247209802376473225010187577458771982744378690912127251472726283125008607631620124978744531754751257011409842252559827576502749477525042149202816815616234627443128437587395159445325984039389510655719590863373481351546450282437943111322659600749346191393818401414588660316768560737635215202081743379389303160135563847499402598253985441066804400625107787180573358007651443293066490827529509774085044121402715783413047061174959248480122484050988116962416998732434519048046130530752975494030869321199187622445349128739622829186265766716654499906892888341617200317766665482511303956734738280136303001548160548722874585406545267355981640116173990001745991681049250717624843224876716344122361156983251098171793143616350006698813170807487978394241924781490549915158355420077229663338012715180959060734747738193269257890006672179913628637582647280876919126268462072056858735599811029083044686660819604157794627528067407029397808636117771806957786609744077735897606111024730065386684185309498873793905647005610912207548682224908786790860356935194665802947998285060708174950175376935735105732377535106189859242925852822258790204165602270270248608998642875167095904549750430607983895285041706799532827918773716734759206154452144979362274915773721984778691146470189588017149255637070255732651056107265882655976306603152648915183296408123216445603804073184195879999495337812580786283409943399688434810490312055947253530993052613422687219240649254307777455085458528449505787214318034589855496671654812934373343677679322757643839573834890468156223555450515976483885007450043764083410187046999143180836567460896306457170963054846685110730437972325802915405570327839599071062551018827153065651196162905354168951376466161)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [16414992826172373321601803240795493396128504320,136926061724209164176963477847140768262,168826560067401887800608888268405086830,14604602643818464637656074686569071,249915472255229602561046116352292199170,568963797081648120675066723649983880745509314404784616336016927932139476829523608921259870273053445430095,25962682755250377268998695906450256,154929522197328192671613944101816335402403345210193,135573838733,24621405751618486074931022498574361195305704354,36348613544294532688310568200706981,568963797782527026917431882569697339731130760542043675234076089924427374395326201046533454282504611666854,591068275460045739036753505586775298560654708042948658158665883666907111045588874335158409212383648868056560901921791]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 143665757980889711779005589486201884384612051106829341278624280753843125696220217096376067394302887646526001151398727832049237977156490238943328433799553948863319985401288682028999051053689615312784248715206284243993845812014462920833572987454844217852994633249500010134789322418466711734969580663393646499459051152747693406157477430950125629092878569575619604772625652178764601155129644235463671438182785800195451921381782459673150763012956458547422358716280750182212460986476411415136267276858343244251457367176472836481842251874817889972122111440317538221013610385724190231664792312934861842191383419640649566619324110176599537189976674572238059539521716992447344212139799077350654119336023329961165047152634794590847882966094214312349796827728416880904557066701636423569099008280471050062062402599419107656247174541917468708491301514523810536446766344833637124282985741097773519169609344556175093672663230038274877221199533201517153256374788167214755368404067271702570993006590860652362845404915327474396532884582377740963204054705828442268120925196250629159503206934647813006695701985876129555243688995212133803588011855740390041262562233438822587686676816663681037740422751735277727444370461782720985325643410601344392203134079169087465569676434679960794053240697965637566699991522188056834428734419002724182095945228905795967659275687643001661160115809210567063465028714398191502091500735199826380548738410799841895637967655048097927796063829656077700726541326046901123667513726033088297328922279793602509449905984095044917593769104561341247018438247688785225655304257008050364918727302833552419196621236020994058481227450451342193437107849392313328293329015418534604079001656382371945025668119145283902195451845300802164001182875821804827095364196114283791532906716152107369457302927891029268277317305590521244911785193558174111452215028675784870279435585370657320561711693893005042525486712278414298042241295814644778652035882563011721543623684380861692864407945376351985615304648092591346299357652645578506199023437347683231725514386469729424480708710253339895768720112047918990382556834715396299275578829648255254935023231081499106558362440946750848948989241810508241389274709993082865045444235646187934091870219643507132786518828184388235912148368116704669510473903755882584931617113257063056009456017477484944947665002743861686017440863613498535524085133265147445002341055779661863023517777917382041864889426003546426822261145610244495357080593007423335079344182695153712001150072324712320012963239525651457336451647014415492928365502858121243222402459505444660773919976660339541244495805568058519042261558769831691353439342116664299481630551627937058309136836090725061750312779139255332413280662403748559478340560920209331980809427163881533411412646595515427377679018143700231275606581688297365024580425831439396199971577811982)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [69453588510943374105843105914304672942567054981052809610616534869218214606570331729305591284135730195,1383023196039002638779353833575171658619925,310731423478434250561690650,1508709612825422694284287068081798901261422598324395037,1383073044360969687621697006416149632785439,13045727514478868266923456182867645500395156222269159709728,39025871806137618413308248242199586,2099763927886437872923593251877,168830779452394766372252842492775636006,310731423478434249486375975,353584464723875827563219733036420635698,20608829787971539804516355685751861,137757234721595313960210583642256963628103014849629,281815159173340778526134768148231232606,35421207493800379325540,212690515951475500046591039888205814930,2703769857682865580741826780347,4314006168646113750109254674456459532926757142405150307433342205795535,26045109764504645928578820706049235,5620392201970728390627142632929494509331520730,20609424062054540361864514261916905,2482868979834837333078270996283308770729195,4660951425692427532203475165280186890258306836777241256654575985412897309177528459205138944102860970233273580,2700651025677343301484253371722049956224237,19797880099580583540143125543132398,4660951425692060332019833006128713382041424364781721358047752325046922700906516612160331298366150141469105391,3486190284213278529707221982448,25962722379003040958084526076075249,148889113616948763062030858734615403763,20608829785552950962052494952799478,37192095100818760441080,980098297466357026290526450644213560253701,2700649696368217878152888342503662612258056,4660955911744164684122476016582816041712110664904604027505710435161367393867963149873387313157298676255792450,108680367090826611231288064072513127920038128049470779829460299,1727532843394778510142270498764369669719602893887281878849878712744443525789134330017768283475,2482868978455613674199140681196601205988692,20874880558931821624253188282004212248398404950,25111423198109535113332885581654124277511383157483258131881307,1496748683559338275923789573420080080966150396565921118,2248360270018290800716349218143,4660951429520616922535289996232627120926527714922147769590125089650952208271779540552276647372920661762743650,4660951425692060332019833006128713382041424364781721358047752325046982590603094697329900852297058132674321775,35421459800942292016499,212686865157389938222717651478962511226,183440278832886201201612417223698750900,18824324472457735336483646603369914,460617562613519507898080701,4660951425692227283418857579959962356973353441266497253105605049215714774026795126105847009051296317537623549,1372178026362807111565593468846863807421950,304680889602792265809174015]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 242929469442044132890543652403946739124336399077885893128848989166478198995021886222546880886109216757746759328423317540817900149102009870643623801632787694651920066680313733245945380377518568437152361308079547129178028223979104181051264939108216619965534873346933014161530477285989434216642021677020857326328938971987041950114370192258284334907139108626923813230500149114830752426072266865786600836692089201456104121619325174649147468406411981639155051422324625500844088718903262544237020468808157098434721381664756980839765106240714438210808527410706621760942089321201237030684989359757817107247409142521669252340001435583652581323389068072189722750742982140649181554426934934547935767177632030744376320788975902616387553590444459445825316247410139543309463245570659550970697860567061201972651406039525110988570157596711162832407024769278939666313879941759632961027040218709178854476393406054684564768155005168179882913968417337659963847542080327149366324731908054918853816569037236642570430205334311270493466975626514415817218149250155723798865774015290121957990772954107573438451428976987374672234641028121645664314731133420303483061613748046594412096671500837631694481684976394545815407907362729205129644335819590255018486482937041754608900082712208811717680231118898199332866305287496481537548639733025947211345639843817565159900393732978584843365841806303981347723069762274196159510121765705290131769083138405614247654730215032192295779982394700708870518243454808381110344088396613283316232568808903163344690604330600090987628571556634325921829608562632456223738091253872929027732137567891002337108682430669384094123143845446340228080287744280014140914234585382304843561081498018709667124253693176934532361066803499939669727699702302637523045119934136481291582597839511651592854295812331385036151650998460574967423641558912249440281713388120466584459943158077412932761191320503496480521821224572576020912290399524473678257964578426569233858041786322392035855326312714915617407330976407450479004817817846640573946702616191715232860649641253355778664167530690049110088217291483714862645118864818287637754243248150670701153367805969775777269445143046534078151870226153759310671469178580368231062536756804695616277721952393730796768310645736163256148597880168473390709927806328669496324910285046023056434038037698582057439938073648754448529716258067494311844958765390676083121975799944190447929049431371185961658807612754912776246397110648544356607859567827533522433392202159826042800522067013870946693118603132962296308059384515416358837498776107472170335876621962927559263146573133987141331636250515044417443891652115996637193448700679085856370927211744403998853283699139046325224119250296128345509284944980377887295544429666619172650356148452110148274540578522086607710428396589363931939088927276288765709051836882239221465005300902260178991549681151315468965952356870131787095595477917461983336939170784543978770422336645180083430616140986537291966972152301595316816596858285972855149182632759814254627047618911501634152756729162619622325357896664964)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [568963797081550333498514771255946457768728560154018720464813516241073448033200036054994115016552783912568,3268295909090913988742438035065,4496472679249391230081975819900,373574903601266207319236221,2416733410593332912086616514174,2297891170954313393351990287999,4437068485128946540528741949056,3763488853013203693685460868737,34400759436557670040780546606636674,4912455596463820780448492330627,3169277632975053034082530238084,329669152269845343660619731597900783237,3288099322646693184499247095430,30505982130228837489339666657877639,30830530399284352705286530546441864,2069001871613459173593639282677774916886153,3486190284213278512113425325706,30505942508893287569753129120079499,25962722379003040994113323095039629,168167545084268393155125295984755383951,119640661944659328703080224288400219793,110282352043646277770117863172953916220876087503233894046768786,1484768762309636777781486467820033495605395628194274964,5715926698200338769422375247999434815471060488991505400846715763039893,105258708695825956097131514980273238888610954925605628286410391,3268293491239238730687069658778,581530805432814117352054427,494488146420560816773209756,329669152349084389163555709875080535709,110282352043646277457852979897662430396886672847824352720461470,13144250228509732085025277803941118475626628276869793128095,2896565264570584359434665211514711220231840,14604483842678171126063670352780963,168829806035401209379257223653344321189,20609433957118720308205377103208104,9456006026617632002532508992797327201161813675,426761587546799704031469230,204715715834671364975213941032007900847,220665883629064880959728941110247464625,350926333013140101358080030046031257266,21294430418506025786934206514259845263562551551954648928951987,271179956122050645967460099145922780854,20527908200861723461599677814283960,3496198979155406643385023733435,696981374021346674534600306441713573306045,2874788522477691342063081152862347763982014,26936109643867417779956117622103744,140913745681813451726148126357649235650,8762912169371864912962428359253700,92810974248347523759699649386025763366454081724102,9244387291868771021079053049680771074181531496213968920271,3763488853012987520906568310481,18175138702312110334446562901925587,30830500683885788242392149883526868,106870599798609792404193075581721646501326107479303048146263767,8141604095638547892118309990171948469500227379693858660056,18824324424095979590810715439767257,168829156215831155805727833967507709659,30830500683886525986080696978284252,996767506261729140419416827554299739851031915157593825,66690969631197032296141588486259545276733544048763995127127782,353583409474011698723818395144558911208,43243335325048703648575686997057257,36541956938209240966662420811063165305217582472938,1069699889406013868998261841645,168827534078627216128399052611515752174,2208725634660141052526170480373,14317775398830681631351659057168395460919959291,680645160655194686066676862903058017820420,26936278010966315509361283783073542,1583419743359142987388688670030970116413065863226302223,134831242798593198850035110392935510854925107666711,70713415551496691302927456543074248796921019621995924875747097,194385427414643349484000051543862620792336174063386,22392612142872231752388036582809371,22392612131991309025996220290670364,128626952476903349506499982482073733491803029905181,353583409474018952278772118320138559262,2482868979834817527246567961545780012392223,2874769911014090769488044296392327064526624,1782779950911001474832217448226,1782779950910965402052049018660,36347989618887069809970804823990054,6228786308278691303830858555485959812455237087472497598250,25962752021862662169265993107382062,7780116269783017920370736994061996189412945722051494041476262559086223213004187042106342298221571466111229751,137394892148245466316869732586806952464659808132921,25111423254985698341095803805211146194404319159180538088333115,289791500624491549748170768529975025468,215531302575405601540784089257597281338668368332431165,33103031856012343342865699922681663,3831672420585703273945420019742591548696688969573855614466540440085778290398535492,11196291815866810011968004041531986138970038085,3288099321908715335158465961799,28558870808275177769406969051881288,166625995613806476520009960190630100137470622998349,25962722369331634527283676212895566,28558870798603771284565109798117199,2700649696043699324495347059436044650159952,4912451969686253803995791794001,40242836260739172444785331632643923,2015865205591647052364411136091317628068429446899275917414993097274631425255120727,28052054064977429105456262200080565906990805029090219238061826520972009306,36663600013810268202193022739620569511224959097976106096450075137488822112,546329209269126762632302446688593689638892361587204096438724304740,7185372117009398029274453119819309335642628121213823821926423788101478,289791906777763158809924318839562706793,334986226631124635566177902758120955755,204715715527662235232439632857025093484,41216391921714895130745019278204781,36348613611995264138558119378984815,1213337482574079236050416886912039377805979827977821617514705496153974,2015838965483252979420170494325955854148586923985504904908794974160318153950863223,3248459852176353591022632312697,38944732330706457938608985564258173,38944762046103104012137697557389184,3486185444968009018660230832003,204715715923878002532706965746575613830,30830530399282434243902862874025864,4753999269073784576075235336073,16822853685241000162451501406843147573739230144396948785683887764117820886128730488114368478453661,27098388731364037204315770187915166,27423036036831769076487460338376608,24442999791361091668432706490513462299604688802,3763492480381030438511077400485,28558900523671824005096066573967271,25962752060549764190503218990456745,290370052970161854091564477485846026588871671232438187,281815158975264327168581900465689862060,447606166437974528901801482594923707482724822594568421091072647088,6228786307182565075832681366902553475247314478613026250673,26936753373896624423361109497651123,180786690857339584946068513693184008116,2608810260431237726641259186287020928877830080221006296644712836339163783638392760,26936109630568790988305223232167866,12163225700840544527145403180251292755143472531969605377982,12163225700840544483583275524155973356643677621755093196742,28315016336897261396394278893232072,1034939117892495671045059533704512773469997343597865735796023227513920196404141803027659071433,281816538684202956434923952142061674442,25963197756447100751516811624718284,19179936820860048708956284816680462730323730381,40891873363218994328232226607898574,6228795286648624836912840180143367705075179761662815051728,220660610341229306806854892787683696596,206045106109607851421407377639230087125,13045727517036719101590237639160722680409099958580824580054,36348613611995264102502930590769111,13732668690003615902810059699139143446690659744077180903386,289791906777793382988576456890967007195,4991675297235109457012913381341,353584464723875827563219691251489120222,412537369732819687757008136026034373599853175149482768853766299348205950115811,121319354978374359577964099074269142554329829449701,36348464991490261164546344451317734,1677031148742571843706129654745170036006887,58862568374311256329405420677104155423026272332320249501718621103188975593,875470296023690603337077613609163003635685504832145675377007271917,927979741990263327605484862375723093219609076123770862,180786691055414826935007816193742938096,281816538654496022417107622021683224561,271180767418438420582623332003373391858,181245115454922399173920214842192416816532108353524,11463966089140150484010824652288723891254632437,180786690857339584946068480707029901302,5486522377953713192277177360387315661870833655,46825518616197769787405677231235006635960620501555098592421988085984075772,36348613544294089822331009730650110,855727453299151705431290333532192108031511412372274419098173153279]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2152176330385657592824346059239068288507712861933877425525973596466325217544154763532450245273009055910516244433384904012830260710996524558770142650989460238938623660310645290963090381613986645545067965801862165762299014023706188518782267036159281335871493426061628165843121570797719405671624358930868180568655710173662228509163890021319341795872662042922474480994644138165847907361803449583305542154448321676175127625390083991388651082120000262711310536981409679951699104856315857656049224783127666101537495443412368693346545554213504391332782555993956424699234496666706214115307615059463482887918578386186854284992338721515506836053124319105841680025884766397540977942964959398303614899053062955228594369956140583844933094847592245155170064215125001461140392396194263367912514890556006391521763969592834110995306305871523085606779542331168160982731440378564982870868909504697320488310824264083049646608561506280639932550457433051207110027244861402837378837523183999953321865873221185366605208004594675614364041531552487218946243126613149701782994852569384233817817977701926981203895808051488504555127678892354098149999734473954028452053181211918187250177886891170901764229220875274283863838522594346887207851352199468616158042803095149609829907006028343586652841004228925638669211976437646842349497307171754207458402132782710915527568864779652294871650090447739970986825298725743294884265723752041092347675292400799833984772104742511236567903511412401497149063490224567247083857743824766618161266264966956734875626049166447312725174127184957558063887713552760184352133407259517907105392034572432629822666979861347076009017970288652139062092878430630836086874616980081281486723952890705362419138753053796462361562087763773155406852170260099963593374369662026164194812511400707931136574409462014795495946573359444394737416132292665299132778408024215871379791997956049020327571464404189548322346425899582033579943426192582448134306696245182725231174976862526475955367811270119882805275542038353834457821065356468370058193033158790914801639499428746990033012635034409020451707486508797411167198763656321504534923100251764478151457512160041435102020363987836691784356302063146612234474103985587359575909285013979003010001303299372623427558952359944325355723265028654875481585349168997494662148478539575310622530837560135526130855398566929926284433149012436834732287328089115895442549343710942519956724752429251086192467813067138390436527214215455839702061210097412979433658154027116970870679927544459185666675577312736236872319761587521811399233348190811472257680317239700901474397536410166066549742874560034233268060135599229667542611017246917336842430292006895118520722607231557150240164893283554427409297766199605840172246999694434477096313906877811446363449990209990324143714158846941728963273553512821323802407633045234927169977333979932591943090166308412178909146440624226882415474647284365395320051888082954046019877778939420220395997072856476552380569714629907658519746782016985160508375823692878017505125004862940500463497947074583713117385701014021004564878831003704912862506610066138090138086737833572773852477760600006539411235084377536597697157351156730913884285913296685624731264120599534726177009503645609416762559363412208936013401603632528186985476238282433368447777210640391379318630272339688909827435904787341768649906763018673179766389412203273095346767170322632952366371903315188201781313233178067602295085452876879268135244780736543755667588465946447379309014120690493)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [126335341539611287969367618860414156917724285107161344701662991614493918433574677957943296,455959624349291980612438794756343141868502452902240546062067981407341806297089,329669314529122175530890734953051889666,190375396545240316585580773562986605826518666027013,318458283744047574052888084259167185444360493181638562797649504414909990019078,30113250370979967816701276252607834188360383412009356111584197204350610757697056022538,26936258217225494326579274665304275,4660951429247210545270766356653784975933367194807134954801577466713034931674720885102199759691122186557432067,343615579333458902830439810956124037380,26936159168723281982628836965490949,252563705030939839641123597313348870406,90988825629423440748023746096770632027795907944713,2983764622400728185260817208937151482700042,2537314159353602730548834691629103726928140,3486185447329408450472574984461,896908659154092586068223442862670747503873595565317661039888310543,180786690887019920381739585985157636368,3268310416200443119517873316114,890309567208051603591439745775227727640857739472013498481704378645,204715715834702797636837746147764379926,999835197529377226767916344217205277752262917137768728,26611719852898038135273174570639641,40891873363220765341770686139244827,30830500654868174100515509490852126,2700649695394573048016898254708855166869791,310731423766811961808789792,2674044787859239593324167930145,225985960004830868458990729612585247011,353595011656118440685056017081438380324,204715716399240931513455381263373738279,289791906470745565996116862691509182762,5278725039999900685954051055915,12283359695003921661647380155012958908699896550589916212450375412314961234894824169375417896116530,28558870808275177571233179936596285,229800549423051318960597055762382858439211754668870684098434503874762453033278,29856945022911245697644836249051459,29856905399157401416938288668123461,993848156205877428237341806108847068824440280237318473,4991675297235325671585865572683,307095643360067401065308493,2983764625483357318853965476566567692902737,307100366303098983944167762,19447632862235581270642834838750124726285902163,307102727774482833988264276,4437082994599965177304870330710,2700649696043699331752591019693786949099868,1687921509249323202682259762540961981374813,348932166708926524136348511668171514207,29856974723795764439373782738968929,8141586158628819130934744450660123121291832237798642000226,3169277632975053031883506983268,25962603507745049926866827702444390,61873882743110768079272929775055310440910392639517419519943015,24442999790032025912097026725531688785735000424,2020950569119281624592320395447563986580041813644757088433298589522200206070159752621995598190,310731423910927149884645743,1825395115269746747472006017120268303739064617450476909491007258888261872278505819158844023161,4753990806593047253876044767613,38944732330706458010653372845957503,36348613582981044359694239849685376,2613537410111780591293612444441585731903874,21696115886713367581569410883856090192613504910596813965336967,236968727547448260767086522288694781277651896773849593785499099530,1595404420911704179633527630281171876694242875129569676,28234342320872701009443107065667981,877076629774086410166747934271788569830662515753605264844727099790,7185003521376989461186718621927837405915550665658286826965435458625935,1104537542210353857928270353755960419593585397139546513,307102136325647616044310930,334986064332213172322938486457334899091,34238985495089327422093532638323092,18198763916503880535684250723698779866188751253,22658940189436509576118584636645058338415616408,307103908510236331661468057,307100366302907668382491034,1069691426925276478632840241563,3763492480380742175149576855964,3169272790188116745079097401757,364229079882907434431389871847338549662,4753995645838190659735422771615,4991680133380983646120796529056,1366734840804053956537292051786639048024481,35374939041074595559646182563783074,204715716399246984997026656185748169123,34888101789465955160890588653887908,760349891013496713358481612170721859339046332064014757,33103031852387927499872723498967462,11329464629925234794331211850185091446995001767,296348689945574140288227841186072373810432578909479336,3479275619725248328994404160306048305324990889,4460688102808745235149595802857950492928090538,181245115454917081531463333616272491819670737002923,51025849581606124604633309079950461147110694036358281197199789,1287211731688925273599216377685689891085294655686058414,15701532284778240906555173642831264095823864239,13044964256940339243058875214100605321920765596294869754289,7602010046388251346548968652300633465540619957452421669300,4475537111060823755150515471145089051663203014889661388726815812592054,66690577303360200516638482261790904947753847081882024176361911,50358565641213340790650407229740524121073879913483186471612575790318133688,3676087670317941276883305890424712500225741958757395103478385048442012646161785273,5716005690453829319751669583890992020991286682318590011152874231767483,246077295604449103071827531261147171378731089438735817691188142684488830394812,130276040052649486646787294716754238863030926033966109917351750566393178857917,949721224338747304732755980720458519215447475836364018733433741073947436699783736635915857373084385550782,318458283744047574052888078275414463619679579300905108893850559189229286564287,168831509936067657213160416713872712128,669741501215052879916647627000404743659969,1604522732972379404910312231926406063919266147078840770,181246186805370930926867942350519935085506869862851,204632709733331668595484455248590324832108215869892,21294430418506025786934206514259845258726553107556761010807237,3065359284055871379528296362861556567109854061060004356550,194385427414638031679541371719454257294722452234695,35957838158070603951602345933139628634022860435648894715666888,13045140875029374798484305082774357634208591039483286790601,7549528886290334563156667743225069206075958330695875313640163673842122,41216391921714895419078755432702411,1921986594145951935965295767297415696196048,4991683760158784831758849024465,3288119874385482509203531801042,239270775837887563984088337166653104595,139213606577682076026877718164925830325994923631061,3049098839365042601410484820981386169426390,337644520323774535094610709665668276695,2308641084900911383697794528023898035069400,307103908510306700405645785,180786690877151461277913023620504068571,92816104154848151054976786972605444976799428911590,12972589758671787959412908022800076551358986411636363993575,310731423911032703000912360,30830530399283614961624373072929257,168831509619151379345428367351652229610,4475533819449107346142040647921916456190194405046912484775686104523243,26936278010966315509361283783238124,910072695612626316541045697085445459683304166545932388455326949870,24989711411647998040291584386441711,30506011840789337616608492523266546,168832483650184955307989907957052547571,26936109630568790988305232090538484,310731423766882330552967669,2700649695394573055270453172491188753539574,218002559997841875802491153848717287928,3486190283032686908988200067577,121319355060043456867103959883122723962839407632890,204715715527669489230079178401102569979,20771703161649568810587267012698620,20608839766454406722777650705670653,170161792300235685547916077430778274302,20771703161649864030567636884464127]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8056886919823246703006659893094137675639897924948238654216931752741603491397087748469686958153428232841812335890897323696838940256806567123908502500574188695703535100786522743482166989130942113027340984373919849657019286373744560588817188430071014298050883044737729885892854623425165249037149136391553570830202326091834696725456550219749547459321017067094104556160408389380040155513901773683087661231295343882726337461875616995108461131440036281660648458745864579686384021325324166702861585974078649311813093069503246828646484582321196336268427321412955604448403088049057545847665322164171770244602202790280337265835786194280276891795291627024774535474655456642328013982446666716760769321913518485216668544547972727023760104853010986539975384828714652852871358706381878406754100900273651099894075828416965926082805170052348385893032466336680801301887115085910922681182053302619060164771196529702688146363772083903425778376795954347495358030407344573624692717999863250767093622708862819042556996549658423370326722742205302963116336311694834284939722848730444858467329116681668220914599757320590605038644643756171438320178175304426143256342774996669512388078365064343319499154093566760993771141233743792392827917037510764094555837575300942937275852022213471401210369294407075522759518185821998916563979542097191462397959622377747475312074219654548181104659934225631300428820926061164090276954281514738162199187437786556154326040128841353734627933243414927591090175572944746568096487006861425253535893962670163635513472348795004383376758175563240272226263579438684062993201171092770623343448046570029614567800191534670728917932087354773696559064383443088464951496957981418750837870824737768408931255225758057976232006850238205602003061940758996327927582641511545534634105010781137409798939139635035419730040050072532922037101762866108542023523743095545967064268109428270634621479113818505922967811541043815686024521351898169180447681504191089323547182652586820242933843592745808784670123576852712254178294273252296879699173602638566602750374991203658940934437238276438021469815700973642876927265678769228015460916145607833200246509776159366343155588111306631979898500707330371718046068679164012078599389542184132921082451195507169581726957247651156487656136277682381228777229564743092091563522596578956378090613252605778026476510289909532300604483095861749323377602918791724341679255116266482689473278312842899247581471829876910616239938160883539086384390048766183991202612862426058449035023764407405233321350974329367630508819153731237470481083644859866837035308409163641678756444679253985254899772299257349354246728404773965946287595881745061045836043289183703244577355178342383864287979989851309485681770925405570445144950126881194051072049421722461800637448614623882729162691147261521247170939073738497905485434839663164645162240306681984254359881140691433126678304115824296337579451375868750204270291057946889075756413363948495015883192554907044515983004224188296375069682980604930201335131863203901325383893343371851139954827845491443346442536235872894935903422258309681933216201905524327069724591653664790296400459046963592549304018468330350749091762479948644621725868095848586776930994654064143375877579686130670790629779524564451541654963484862933924015081942310858479813822722016230074302431471568109401411742322396567001482247945119029262276849208251810413906023962034608790363366810775572102408575030598277713487477605874995915682427031173557002143708147404567155645644582)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20771703161649863904442656183230978,20608839766453373506935746203689477,170161792300235683924530541357550215686,170161792300224804034947925058045026823,20771703161648535594745362510717448,22123722309989984618660947340798383378421686793,1269191417214487788624248155569015771167380030853751306,1484759985717521313234981093504318798254435116671836684,170161792300233266072891312099200803341,20609315177742633811028386988892687,10397210098759738872257677820856576078762647821048664564240,168832158973174973033452199710103118353,12163153803728908424166984909817487608299441438798980063762,168827615366786036211611548270871912980,2053571005040884036018905123200262092929384535801012806092595354256816489678701246506863960598,170161792854836450810939244587658453527,170161792300232058770511305335214383640,99640555960147217810754136388335587892786938465364324692271641,1484759985717521313234981093504318797822089552444269082,170161792854836450515575138034594554395,170161792300228430812406762348499378716,170161792617151962382486343483633115678,2700649696043699324495494327143859666952736,1511636269631083233860247126940818843490113893114192421,329669152269845343808517943360749445670,13462207169725226381918853267535079741531158491879468966442,20609394367216570152444676750058027,6228807258538528622532467647676520076609579356705065804337,24978190467495476760430668757238696766329659954,41525543695926138536937329982878479108476219780769303961640110137742664245,28558900523671823951052871851024950,43567457720965612307584063237169722,168822178442924711469954433257506349628,3288105365504759702577319158335,1383049117526849098005517111652034520162885,1069676919372557115727129190982,307095052920141854283801162,74126245871196520353485716006152802996846821701275166475592282,20609156682729027359416502955418203,45191347976164323072545285265433180,6228813244119153518723571763990166960690552828405149966942,348265605361961126402360251552511631968,20608195960244572075518170858791522,20608195960244572039480577746805347,5070913132336810622118587703908,310731423910997518628823653,307103908510372671103312486,307104203658229471944516199,307095053028228245340693096,307095052775991481835856489,20608195960244572075518173006799466,307103908510341884777734763,307104203478081088803185260,307104203621991767179371117,307104203477876579103515246,2744205839009490307674677727966426711335536,11419364616020619085783531146866107765105762929,2744207168643302652971407589272222521238130,20608176079457992611257321358631539,20608195960244572039478378723549812,168822179037181870983875890210017387125,168822341306391234731301172474392519287,168822179037210885203546641310210335352,20608176152002101293591043488785017,159315008614364776814984670153079013907062977077882,343626045086539456030560903396578108027,356253711046496156823147070469241381501,353595255054926325077339456348680692350,168822341306396070434579637587354886783,348942957069679119522176131637699486336,3424326295380596937327513257248379833487334138752401434871105872339585,356918325044291887705864444377319973506,351601413061152224214249216136198595203,348942957069582392468441602015637906052,354259869052722055960056830256759284357,343626045086442728976826373774516527750,346284501078012560722633987895077216903,2744207168643302652970965173665825222959753,168822178660833594145272557286723953290,168822341306396070434471533604112441995,334986064332213172323515015379359244940,6228813206115516428318190507457458707338423374938097656462,13143442065967976020236445921466012287449149139066489807503,168822341306323533999850955709540115088,1383022527774171017657032975475254538281617,168832158656251441906094482933015257746,7400923368713731614709378783175899446572966125968778487310688718824083,760307501042462923279766018925934654297703458390778516,3424150204695621532447844034427802735644891916951034044584335169921685,20608176152003281885196365321380502,2896652329410025795392390758504330125451928,2896652329410025789348794786198908994396825,1383022527611862213554841639955647165375130,329669152269852600905210493288031593115,168822341306396070434579637588161110684,1383022527611862213554841766076227941048989,20608195960244571949401987861619358,760307501042577265465805431066695649136739364051722911,2902096847280285339061036495735504072975008,20608176118145094614493343409152673,329669152349084386507224563260906676899,307104203477876579103515302,20608176147164036831871297804346023,168822178442928338247413277145030468264,2744207168643302652970964867352880840843945,2700649695394573077033331588895350665913002,329669152269836880294402676062508950187,1559526750019393195851834950636048182742323980616704684,11330134402671097382028905827745991366681698989,13144250264683235670025878467038818213509170359044590346926,1383022527611862194212028526121580370076335,168822179037210885203528626911700853424,23729375882527093594948008260831531813942928049,2896652329410025792974539155303876848067250,1727532843273220897579036193875011821647785466091119761619768173520146503071825512972124693171,20608641670655512716736332339749556,20608710943309770149683607255818933,11329464645880271367343191649681206351823446710,106867608382282722270900547067870511022417288280685205490049719,2765985240126113960406054371378305211179704,760307501042462914639459527770323053570053829772288697,417983469433201189500738309209327491455913356622196792773176304314,7185243770265250372906869105723863181196156753656882520368136868438715,36665500714734477914480863466054867188465688296569110485384114463093924540,6228439051828859405042352602489123523640403282594581553854,92810974150334239034447874452064928439464324342463,1882446482657338026139178366792110832756401377091627918992053665674259885577052864,28050395778109367388199121520620020823551369620980125710060028206560420545,319035328382785717596936458008040186562,2700651025677343301484253011425283675136707,2613538739745424575543009776347244610331332,334986064332204706300426357085250134725,949721224271920300503772931576700147980629196360539028972416377720176171832653808556511478034989241868998,168822179037210885203492598114681889479,417983469899142690917182318765521688584947288761849536179060449992,20608176106058788329797192954159817,31389060583421250387415162856553333388752545207813414740853908055451262736658552136394,2765985240126193182518036399291826097791691,168825992159932983782949604261438169804,6228439051099045391908450788205169350808774122068548625103,1592451458994610014725722525000069530260699685074313936,2896652329410025792974539155303868258132689,417994115888154951740606693319337234081180700275334436132371931859,168822341306391234731247133676910584533,2896652339551280122075861096601759134065366,2858540704314405215737724545984237741908695,168822178997577463347216220451135300312,106867608543932111447786107930260286797946301351341034547323609,2814984561349040183077550967537661593592538,20609315139056564717343308580266715,100625282621472133901585280773027939222982109506611846959459340382693282280207029089951659618556027612,3424150204695621532447844034427801406173507216791341059661110855181021,7549528886290334500299309109384947766027361884571378827908235233469150,2858540704314880681440896830166550954713824,2613537410111780607016584201363643527209698,168822178918339627212461380416308257507,20608176152002101293575647372780260,168822341306362220511522323987220570853,168831509619130825835373284998531392230,2765985240126193201867785885317729525572327,1382991289699117480887793611243466413843176,3298179350409077466809254388457,168831509619140497832226012390634693354,40891873363220322493805533695615723,696981374021346674534600306441713573470956,239270775917126611701516393387417412333,2700651025677343293021772310160472564179695,760307502113160066226156353838544343637126606863049456,2373978620878337134093578024580367381046003,2308641085631078129429254663285999081366260,168831509619151379788204296896264413942,168831509619130825835247124834797265655,20609394425247961189200049207190265,119640661944659328260268279133660783355,6686488073646421986717178201499990810653981098848483578769409739105029,23594858167529844208449983543747379276386771724,6277862087835232846643609994656959106778205552976132842254,40242836246231324307226501060010767,106067228877151385419309278831504256482633162117932760737063696,42593822826992114746585663704048405,19492234365260308427360169792809627636250977047,3307908780684068545184770794264,26936159154215434277492537510372121,11330090839214862189328221065865715422581760794,168822178918339627212461380416307766043,168822179037201213796971720873956778780,4660951425692227250826281958608184976678222426716446676282104904286478496532834413720509276547109707556430628,271182714410918124272408408377535505189,15701107611056231523275603311704538177753097000,2608793980371314764553711198641674317980668813234449669486794827550985987911951148,25312290480581037828008196557739621921562612951298845356401455,250676653395895940055003613489916134766570007351413783359214177443610098170038540146320182,40891873363220765341790477348545335,311057931879902887745940554864323601209,2460580102944897085043598699483674053677366549239927990513951868481653379996689227,343798405829896234627114702243395238328669533090489757753908608473894617162577,40891873363218994328135462066758482,168823639380556299970306400148026303315,168823639380556299970036177573314306900,1383022529072245182721829384959144191337301,168823639380556299970306400148563305302,1383003253805517246835664551802122111558487,1383003253805517246835664551769135420547928,1383003253805487529021314358940339160752985,92813070812446681102408589897147661397931965490011,7405778778506739466465651258507307617446223862714180510556,1383003253805507340897646203483254245761885,1383003253805507336061795351039161179317086,168823639380596198802232528178721858399,1383003253805517239582109634081360372278112,168823639380555095324401688171103134561,168823639380555091044486785518851597154,7405778778506739466465648743419192122439110011054809424739,1383003253805507336061795351072147870458724,168823639380555095324401688175129961317,168823639529164719994909052310445630310,1383003253805507336061795351072147870327655,5796806539406086873891486070832207631866138507057993732099512796980072,229794033055510753263295640688220309982850048124829341466254639606081140138857,318456296041099704195888416795831286465553632978089164058377036683600778601322,1383003253805487529021314358940339160720235,417987085534133485655384722570401036853489608811974549760611820396,318456296041099704195888416796561368256417946033763852529836553115746550522733,1383003253805517209356750030012631134348142,46825518586578687755623968472445561360564569445577908813268245092025967471,1383003253805685604263303298242839719650160,1383003253805487529021314358907353006613361,1383003253805507340897646203450266480780146,1383003253805844060588331322475284781081459,6228439044155663653074158187272998938803346534143084307318,168832158973174974066469839248656638839,1484698602648709853190521152855518489741227749243528057,281816538377208333506765045753231713146,13069882286583705788446617876437741476634654493993729106813,170161792617151962972728101849643557758,25742245365282101608285748515481438663850393739332869659919263334982648407004728796031,1685199085453556841346153646639614230480425181879380668834816236561280,92810974411720284107708908839424201126168291779458,25152079700957245532519607839695747,2816396549173587871499977737803533130460670817798024526670457176986434559910454159,168822341306362220511594396975226200976,220007841478445552796772317168444482449,760307501488701055806635473821603625001399929373041554,184160625668308462249067659098075226136401087046547,2297891170954205177217217209236,2373978623799004117017057022099366553985942,11329720558159832536891078458648250420499293080,46825518586570853859098419933289629094161314907241834219896228654805885850,760324676095563211590931178340953808935053039721784221,28558900489820572638091769029829535,3424150204696626954305014220911683098724221807128543316216063411200929,46772869883728502387029254395958926088951639942052,760314079405647924108975802771640532303360616363565990,1383003253805517209358668761623269954724775,1544588740580037355207428310625936332697456778359710633,334986064332190199190807154317267444651,3424120583003075609473720591566590954575812023204883349710486659769260,249905249039367586058801637076544168877,20608176147166398015112732627444654,3288119874385482498208415916975,11329720558159832536898331718183812847806686128,187083539707316384563356174793645646852395999601585,680645160655194686066676862903058017330098,168822178997587138443230054005027021747,4413934391851900094143008211803223433388373935844711572406,10397210101682742146919483008226838427341760294048488498105,8141376620582026996989572953973183925927686154577112114108,3005542694289365975941809600739258006447037,140914395382511031741242093691549918142,5001584849780512965636925629377,168826073448027718991157546136606647234,229802426886808542473507322131369323416353674743416082001284276005544642782202,168831509698368660346652479570761229307,24487574074457193256819918269624802430410859519]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 190502674066280781562631214027354875936195232492502472316454734526883760005414740589181422779183157388250860102964837964733925465956843981976004052614277576808577392709579532179930138127993999141759719400404837760580210567195844939035442422088164910875899936593710344663822019323661557714187328908066635291883145279708208204066584129794935888738549957571290783276932071224613782782413863350527877250454865815501817145333964083112753943454382956827585863700694203268245103349146960862976814139732147451754030893950001939502542540425026117885341758231241714880988386856885823421627672242374902692762326811656391876090843060191784732477667361671293887263453718496916958394950080785911827162564084462109058520053854239634028951657263621950952707025630038342894752404610594979813758293847315480182352555906073601306407061982388453069767807606093287535721509047010691495487735275069891504022060119864064839129368512791634250607740532831796869302489147101946532880686378870078341948577787358759044230862773332670042607759199220030832158645214038272590879122256181116045207957863534365651837731967030574144110281865181791123290999050311721732290923464588598703234354247273013167464070147638899175552613903663303732462179317747019488548772822669010938578128041319863067435067347103740889132242040227929263976966429985501987881684495063347153100013164476940981777711506080470855536033244321169413823748013859357131587498990601201897185760112469609637013123023839540658219830812298946520384440727600503137382471817746586390440953848881509429524622061256614330961630304706235114230677410137259617017420290745912380403594692196435417730207474999598997928754302476601021089131839964250717433017167119144899750463378955650516864063890498901131834850712343530637252513468784356039039391667533109466802857334361975768128446675431564557642990965023093634208733295800356266352418015227549292048703564611819829664175377620090429673145168044978439067823329685788740363495324729278182593877363979637176982891824441761292774524093600633967599508447989017272461409848078910647598627636152250732056961623039498941599519271095681735609881129858949198155192166602058977388289043626256656678283139568320546960431678017647300451984374308125951872461453074179838632885088275526135227645994893174799009182076260749381337345583949305465952340669044471385915096937600259912614511493826115557086435838916628359097535550477365204728341877494469320788874601550560200837030107862246914941034773130828068217013007538880208342259802422796640768703945881634927102199181452973039102597222800358956856621274000072118717096137486447450431976752334487805271695069979930830840534940404582317596993109463861857841176692640826786893538696662186374420495144347116865313622963635531615139016594348754228597656240167097482000758480114739456276704954278866838243628436622323375770718907824489462594443130082968393680986538305496564917722180671908268624643190940793740805471121771046513489350972627702623438967075197459212899273014500808222319617456055866926610557621872288832557963563687790534821801052129100283879733100798978024417968319561028918468227152074362874629907694124514807851166204665393137191589538915755428295226340353858609176413146231196458621882150077861254152517181770013891380994956352901098663871491710997601778578932519548048938599281579075120640285630527109411363656908855878968203219620939166974870662623328267525416877341501836817733546232351355426607928883193109384427853403934993890211018510870195788916110311130181485718734288224275152635500128540238820141209025297388762382317987494731381171003760218520738799258718467269848984568974163444995530542471338114627036831344545081720736944231847713795962934742932178500386009127822459182377782353380031387424803968811457623027322208240096221361644545783860397722145806075618211348899264320998246174574836655631652112812686402681447381531703066078905925890385302322386923781332712735101980981223773387194900871788396161066984278107547884955628749079980572199479275144192733681557789662099049075458637813666590777477394056630731175274230970679313507836735097029582)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [334985658515660045316623103012167787611,229802426886792083409926862566921104687436429593159930544748917038205592773860,949721771184795154253944056553603197478432799672651650779407983263240955743030643998546820585077795300598,1383003253805685607892589514247765051581688,335650677646634563545425510319470847225,5397725662351834653604645381373,3424323006581291842946762690392834546057014908076197990330406012200290,831064975392311138784827375127092145941089091959178606286350853476,12383833160881864057938335202553369607882224342971752654224,10397216089820727152507932291792398404899592384557654222226,15421779812815673564472958074305957465202069645418864999164486404735436880277091231141,334986226611317596708823576791092045225,904025729798185970027545319642007833422701001007736235,3496198992732408484000396879289,126335220226585993091639659607572013829134439347883885735060271520143074419521915849909743,2750775372195212946711122924955405050379978148600386550141875851123084395671872766909477956173930519271406085577402148582002538948095]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1712094052368333506623726550320453728648457446341623522421574271207569293286671638863177166818831441765715842272490086991940376504154412907464814613520316329820477919968244510988922410633135243683054047003808692713563158254119545015936464082697967353868691446409138437984933491533932764489870006933417660710001352126452150690473027854860131427647017345943806106023389068111108377083131724909531532172204915788498138763516942568089482805381375645721734640202207012625788554223971950375794832493008846495842480351288102497674725353356144636815651794713732239534149128218500267041488842862590855340189303508911317569918947373016750911262207979680915220630549875113341545743798502437558176824152787257820941513539389369035083494370205493193369595913076438699490773827093121406546947882113991616630540114875968249901045833401819872194891585280128378661018817382095423934355059161529028631305922588004646795395374552755026807968112044508475827980308893061775286131261020093220372492152050348642155835935861892650975054660124783271542713516014680065713371015172893770687392158512435495975110572025797594206040351254161585922185075692044918575947284244127692767921647038012086728776067749686641199523403856576523289647160232055499119584520518144893433663509518249836199868327549642220081105634703302875912263350789470208969187960550150803420019092415355701716680888349064085622393582017412073784144305390732519183933792119136439336221858541460990681993667797909158950562756531856565783161263536329844514247127014582930675329098926754701635555954200131025368075329756574541079994260475355071449028037567849017739442045056640980466298558642984388277728280340503329592629564567369263033300108097657313670649353404921199426330945285461917483706161042714661961687249222096128546522510815009517303947126761977925734667538378000288854580578910514270094971475054912328791445480094868304717308616691386896886162034550990548701936157546879522303194130302392672744183080763637750892747976211697833120592697125043525602108185993241420245965786631381457411396420774602522892352688909570241196297714789200031181881698979253846862064229864625041260383613920956447349266181381376974237630770936095610295598456392684593219443250824556970674602861531544137934906869179552804580311581851999588410652644792822216160458382458288547721887242415243062923551802063630380344795377718464921752808750990696858002831198107390660752306024257877800326670000750800396156340280005996320463567538882704657665057349438622681548613926700069373087274752991322517304601256841333143365745443204785688028549335082204027722492065681157115093766272224422418706660150396349672545177626694566489669323684461288657106395360139742022354326046574359007502347274639415728674888576273461751195798416250652786037095946111953377793394019448162417379791860715935627066288988841715699257214596195951786509487702245)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1034939117892725402550106369036233138304254580406689778853321896251905725660328119517258557013,8478221264719350075044131497777788021315044249861833236973394064525524599271472363464020881155881,282481558142110929141045517729694099244,83086567462792319633704725127222568751,30506011845625926032568558944954160,46773449762999342287297136015616012986113262200625,1382991290348154585786057447724567490635570,20609027935749079091777653163075381,20771703219685092566575273360697142,20771703219685387786538046751450935,20609315193465016064791218317371192,20771703219685387786590823309584185,168831510064860572209565919847842719547,1287149618003279310316477101530258846530505792955000636,20771703219685387660360289492084541,20609315177743814258525112983496511,20609315186207180475580648375330624,1269191417214444235142902352633927101127765149913196353,168831510005401971557370130342640756546,170161792775655438912126846771149023043,170161792775660278157216205044736534340,168831510005409225112287912676227426117,20609315193464425066342338506139462,168831510005430987990704316838139799367,20609315186207328373792411223992136,170161792775646976431425581960038065993,170161792775660274762979257877523638090,93547434880021655872470303656468110574224628164427,4660951425692060332019833006128713382041424364781721358047755248317882514387205485785160363908954947728811857,75762076223840445500472347099612522448146833920018505650923596738810399146612992275590076858891481027542782519125,30830530399284352993549892046989143,20609315186202458072965614733240152,20771703219685092566504891193173849,496993402503906735818042423436762601293293688360112407978835486564,1227508086432039206851291318134819213608400464951190442434997160574968637923603337244828934003368646813552,3424120585413776923993557555572159635526955453063480105154765534635890,168831510005392297199262103921676986227,154929522131978691208376576597057244780431301420916,506618442467323331001108687090919478051080591226821568448293241681657813411704,4991675296792387603650521900922,220007841478542279850506846790506063739,921533980346048045097621691167371263499581733506959824466013464444,168831510005430982825489772055267518334,34401264537855543892709534736852865,10397210098759738698027123701188304929084691411575657211780,1677031148742571843706129690780564124739461,27686055507051353497643337306434215351598586473042835479563711641133137949420191229834,154930503691471067157660043812303815550217762383758,11330128929570037534293193604687463885791569809,15543233663906706298131953738790838776264832140136215952799083642243017753951758198682,20609265654096875280908301063563163,25742245362567230732749927022846431904212365390379420489170737632931410321318272575394,69453588510927458608751638119279563901060859811870442353795112939998086170037799266818908130660951971,1727609431233879198779462625559503562355665619550496844962521371964314230273469687045534001065,2744207168643302649345958025724091791452075,40891873363221060489695656701372333,28051029425721527497960893638698768308453375015237956574218827684124927918,168822179037210889926075269159603185584,168831510045023307550047739795065481137,568963797081472921655262040194082596634148334331459953421202845052109634073190298045424221756625445300146,224758866656787171577479381148453970495352396445592379392612825542075907217912019394338526746790881903884522769249883629547530171,318464910903363893586089851083216464140245854177432967774366296975768431994822,318456296432045259344935520891955616291659378104008595463981642060777505531848,168831509698368660346652479570761230281,28383405299363071142409935447809784975398132185872957393534437208432879605,168831509421055581484638073373077022711,210886423492931410900666870161658031120201717718383370430663349173216764509241221048739839]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 107573923386875127114868047316487342334175624566610492184076468693668510548242099001236337783436199911004005777957563111682794502691196038908024810743003919508827838986704125938224546709151572507385219451457093372581084629514957689233338573055896894471846701221955363062034469067588170497362214674022054147609949631340080731879070460512028561125314203502710733588084464717220753210551479173638046783304040880706239703404277310050151390350220255778308714933801903933104091612435575025529087378276497588331800895076100478550724019430616287209609825757694701645576954465379265875821884061551087261282676233920722034106335515446387877931900469968803724757904952136120894227410125374272400708989434254903275526675773608554367413702533291352892604816753004603737415721503192730139978742081644278029943837093245153031037878634331864109150121573000608124407147663570398849418917471519626114145303243136895732504451937139412164064742665563051605059649121838712982268933926335205037458614993194389329336729176629640354679814439683299456447133604610182139171329992019223912091705465229493547877774826665100368536126283526590834940041330373853889634356865133850811925408687736672827373274557675359202875383180047144796326061435064642852422307553257103896932424111776628117665401114748496242744233827900598669355512526840628342867597625456698811803455465062841273141496621547896200427583540439980005079784939868411243909757732446164387935048426756295523562841630238487065264113012662476966538444354868067134638291233650877189449761060476388523869097553578132059134999102935410047078515747879759716577020648902270885950809324774971788130020819412027368166026639533379371854062055345813253854633566652108841332210625701052948853515129779440271835218652968843689805035554823616787669655917379838511333101604218545734973011661744214024384256700707365618832865346672510698198787113383016094669495115335875546700433536095429170774841543691207189632120094522349077881551456272511743162516135748575240757858469552561406828024743125569029351944110010106092126360679869368869715217593395797444976922899969409900920895699351144032637900914626960494187457636794445006703513616176336341050331416498852037736295644282640884406343489033004319701773412101308390818105655179634228240141556110930872180623734585872645562386722121662667787322164622706893178272145952671049974379292656846197876839220561888257207187258006462559803513809014493293831067201150528705055444836861973421147787761905764228312395524963571784217377926997581975093421605286166715667065096055690493640638770662802652072515189407655091753884711030116323230189269276672517348185162453629447376300488482780012521061596921688771611982860005173654873697605724247136645514179992231136384593620556042377480484608628479657120986822378385247557587402291023299097361785626186978735607549481235005129745270194900030199451481901817580321515778476707237543551150941287989788593374294947654577866616479907547889385101921899790908101034878652879769546183675902507302783193004146240610918353445244158120848)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [7405778778506739591701527528330546099237801882408505092265,18824324462786328815595410224687391,200727545010113364715798584118982322465,1383061744300412747544644230631705923561805,159680383833100161110822451536502059374239663532369,45058024423838713714915929910679316540968867287405972782726033738799262047,6228813244119153518723571763792069954642533452227322685798,568963797782584064920812014265973383290894082669724200764160267649695389352391160818260124128835782420861,22392295225386323842626556031805822,3831672434499664353932514997137858079681707178688160850349080213148052103188785537,37078760484187058052609312118745475,4475769130216905270775563217181511855599243374193176749229648375818628,168826073616409331934734197732076464517,14808375441031981143668557994667788285251791242,92815702692438569613800972872754397482008722319756,1383003253805517209356750210167612419189134,3424197927944522399653429399255220740777999879789789620876321738566033,69453588567981374936155181280629326172960440229904904439101203346371242805439701169824800304693094802,6228789297779755023058852822834950068174029106873940158868,11476679599173477861468605999297224510253515084018355710360,69453588567981375604014312846673195252660460426294398884962634805473010458836831521411911322760751513,851193783746783342469072272206825539839691526166953502803371372306285053252673803035468972162406145960347,300363781855124591138787583446692557094808610499525080696114727676525712353696,38182036935242739530247480879728525129626015284739722495543886844909442211727402094447687546998347423589788133857,4660951431434928659810403898532361538636686572972380432972122571473862519833348802442930885283489955652413922,11419364606054005523304158467867136449125689830,1043088754678472771660609035222354134246944515644542622915057525420460421713307844058910960105,3424326296786594157278836142500923802574466870619501392137851648616959]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 851987003242391525887975119450434159005485761245915993103799417310118594144480052938113306452139174003238977515621403211023634243344960312821783576551376602939543291537314903515602258779758264929186224395097259057042128616670555806748953400493400487520807748953762214053786727510406036393863852075823827549461255216013235061085846927019350200978826435691663843447364811311761627556215649088833393792147774959938942121712464680958998932029844657019953406191113719219918152375095548121027781071123425871206469727459220370309041035830685522500912762450783223541119033509823059383848952289288991440783137661284427886617055615559589033289472700348321641141558581490287425624706373498755128823275245505882381582095485222898163983912922938979062504527539809740555930363900847480732575273912534548314278961488113317059496415525774407243245705516234694002671632849869671598808122065474008674789552922513641916913627292571261927793438144935612801718552972798459593937651405650000456946224064294138885641135951891868957941038158244623256667034266432376424991828279853314320657540208639971471269074319191392627632440459687224810216751431962299728448692814239582515387237243772920540550491277757887123014762155167645075971429175368880492577956282910243062232572158951087329641885845178257759261289437137366431170733588742072754899825979449400460016956327118468989605491946270860349705913767474239229386088825754218202225391819457173845944267975448974891037058883657353694071179425577947300644269902450139567792312261699453171662347177373330136810035752001011720819929490809301468550512529993222893980703389477460459283038227489627519420543338056630234462599071058999197758729818066463744801841835980685332417812933268049325285143291539318628245752312922243693039166108531130388862412267488944733501267704182176904217875136168016673527778009158714060592053317970245526859903638231317772964289620569427512136255404561503129200367948460929829639339752851679904936340585009761156610281183431276394832244008969198815159594008812973579445413250668896582927176763434937668719698811615900427673191104210685892435954099999459478915416338539710291571246532104465602230483229927199237212334648976571635483169203059827914978611107585248123922852964186972952220082119326836602611176709873151202740305536716843189705445283691742780480009441475460202790798886738801495183289032965580030258766983287756331164952861250159654426689363436234062751670487206887025538618621335109658042227052427600122905430248938469122705945727353836283720640867233448642706491961070790700434414511914501539229502059929185170036152308607268524908498683061763237617063628760551061138761198318942395331309265432264412141660758210176857214375823760077309807985201727246075059768283171075537152607545905168091193391750859809400871293353157721659889628906634928181728755735992665890788082029327266965137556947673992605992700)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [434272242054549178901010724865454108098339515256968954400387681447485863832110,311059067694840692239484295909053442607,8478221260739913932636130527420572042597709989002063530163693197586213621107502401862900086057544,18912414956202468136708592332267679434723830352,307092100936607737651145339,8165896549966855137409512398095473835904171112937800411799,20608522776423798771811445791697618,4660951431434461327090785193403422004363743070253428327196184519711114077763738818993901780103030772993207016,1383003253805507340900155014749065333746410,168822179037181870983875890210016897771,8478221253774656678069561656238288940246021849265481895788033651626538674504271025275936763390700,546358536844792538342469050829651117028639799161224516250103818995,310731423910997518626859776,23071653675281710767188875357653997093898273547072276007230600259594170672914710506245,51026388885335382331475800608863483660364270321987259439033112,149449872458896125966119768019791829961089754606363,6752628889272586431985223812774694246858367414052108396419657538217946431806370640051112499629974708256091044,2308629783948007654058727977589976358726568,6752628889271852003103911977765072063789171002518645018238180385424878067156269342735656886526307787071400881,55317535860915012243585066848588586971440405628017024207762170001443946180196865940010205131944625487352585890815]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1482901865608492334363034018930487961089671528583897224375695666505178787147860577548989609759302841229977688927294942904262431076497779147842447028015034025507519435620705176211099320864256857808619474134126252984609644499981487619833166986908665222787331699400464747398757000367529250240367787848737132482068575931559733600703552975622015049731180373549330396516104855829675736330533647553021722232354872873974469974749961182869681103095803910813004659046781707487889462642991439203432868642849016488077360555362145748393388592301350993717688178121140879986775677929950522351842354892205034783485730082305924884839883991323974338739462074759659615008094108155256580910491134303435991572410247659967160762525620806543549295143451782384913154552169234449781818690703766492014244710566860354811846980273875756145696367431408728267739696433289455041554537258384641421512985613616031498058214445362017010972240033420006385558343119207603199348664594145306609024951415561322279775874092882560009928184496114918858338932190305476353407522657988916027275902660715874561582395320964044928967676765989630166706442333489697365170442605468615066765453489909979467480666226998106677967366861568570398970549893424415801622945997094910946282307956123647518504832078308818934230234133947327945463685942749556507558405527655537571255657672080553167519759809919656039347875234650410049882267924022957640447219235728905168729404418513343868929212174381491631342715838881755612898778095778920319972315718071464011450461009434126111973013416243241833110829029229493717573682959433414812423979130028266683876697946285212372519604390018347809178405333580565676082260851615982400568844374423325607398325558440936325062547707816689473844730242228257254142912693988566288642150335531410876986535223345550972526230702560728792102631066182317546854882910557587322602393840333101302861075549449341735548544186627895509350181147696209183784472076772548134836454453943222798650274305479142671984704609854669350908659370494041448040403040877369121614916772280464255925078721061713110607785395323017854197977910409456372623523035234019783342746502777321752377550540034008019590724673681447080894051564324422847374601698087600498501135239571213076027513609561784242868836514041696023545029978399967388339077117191842303315900401746435261914974015967081106015725852139096095486642791475317946262781966011163786797824988569309843010882934349243837394886008658020141327395946587084850826874167929285065181267676714224228062312529633904239723494918281924530705589225047765962113559530223140564954952768174001522363891719930039840084446252101965720567004432186771996090821942485603537032818500216790293749159438216734745352560708770325947730170309983504553209765370718016475420051663039735134393278572146822850423488066771751297064255952607050995807370878310761643309539219044817580797056641224620157639910847643230477851587350564521823217544)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [69453588510921987506745849087904062998495411038255609706889925503920568423279047752616479357780732957,610545025103565217545006110,168822178997587139181568191314117831712,310731421695004396854717473,22554891214652225171886366141819938,1677080330746897808248715379322848914582565,1677080330746897808249454311946304472362023,1677080330746897808248715361297448577707048,204721720061820353606535686993974832169,289792312118927966442016456561235995690,3288105365504759704776342023211,20609394405905148201473367168986156,289792312475454695394662446327171525677,3644650234838350151290476473390,14117646591067907323718016650292271,1383067729964054856412584479459712412429360,204721720061820352868215544289230990385,204721720061820352868215544292989611058,204721720061820352868215542090207734835,2373978623799321053848582509299845710883894,1677080330746432330696274164906578658077751,1677080330746432293219573756853074242186296,2373978623799628056933696275595872251292729,1677080330746432341585756288617392637094970,625545030881872990389560292127590518700376228666888060060272442799386435187033594183121157655005920136518295833652283,1677080330746432293220459254611807829109820,184525911820200590070830938438534546981729773169726,1677080330746432330700111159733703304981568,1511698383896711921135050683905439297400284497585646658,13738642069478586845172271741345897167610063939,3307912407461527382483278539844,334986064332209545545263469787696999493,760352448552066482242083790407268977005532702596934727,92810974302819953101395931860627396389634173938760,904025729798185981327443775797848624372934029034957898,13045362371085462823216077628205601415764929346582233099340,60668139954090177712163381767182855489139761684255100447009870,996813543697125871265809618908138895984395887809801295,417987085534133485655384722570401036883203796975022403408906792016,927979741990753338201778390033101791356776174676290641,1125538959779220269032716903611609580590887500136983634,51024696869560596500529051152104456226466817150976589601811540,3089879209055302469239281806364699941596962620283138944087,318456296432045259344935449052938759519124610990533406919627023138155304954968,27436385089939840280454026019098385070233446831737351000074807805429187892811525804972962696522670027126126628664202869451865,28052054064976022985627677909881193024408314644100775666311647037871238234,1727609431233879198779683629755220031426001464586184324212867139272984730475917623842963205211,168823639380596198802232495192567721055,417987085534133487847637211233862638628537725810977333662854524003,1499433556519033519947309505537568617209525548020181759587814515571196113231882886438572895333,168832076863005829582693676738875403367,168830130405317431198851884505102855273,307103758846492568335723626,229790830402507082063665578747348099549188050437613569337997750225120314633418,1383003253805507340901335606369778986626251,11329464651862040796722559411034176105181424847,3773548325494663492370518093081,2531869637588070595718740024508184168181023,168831510035150011414290750250604768546,1383072373661743703951417547827908744621349,10280472514172283188086832824158999386339138088271718145863406906392085152766149054134564247678251,311059067694840692534686244283934715186,69453588510921987506745849087904062998495411038255612264785519569397950270314391155232325106244103481,307103758846492568337296698,307103908005771600743116091,307100366230909448509205820,307099185603259934078938429,307103908294037161266916670,307100366086734873920548160,307098003408192809157799234,307098890167064992061599044,307092986488422860906245445,303084592264995999233095024230512471366,4595504256056475595731928132936,307103908150027526307327305,307102727810516029052235082,307101547074766929425345867,307101547038738132406381900,36672854840491326939714692990676301,2515756519311833917467180412238,18198791131117866374701116956207103027618524495,2613537408164619761419970901333155240160592,168831510064860567634719243005367561553,92815524346369336078631532366491218702825454611794,2744207168643302652970964867293506674371923,2482868979834847237802788119908331657899349,18912414990098512225685077558886995091074067798,303084592264995998936866233137473269080,92815613549351459591379160254450576494909769362777,18912414990099242362715411635385197099650133338,1370957967671386056936131592185068923705839429488094555,334986226641028157650339464149016522076,154930503598887011909383622413499106737822228557149,307098594983131015152938334,303084592265006882073147864003897470304,37159692092102476149758077212011873,303084592264995999232014138316289224034,4595523601084369797484034567523,4595523598869589429798723431781,4496472678215778937246222429543,5546274849882171405108670606697,2482868979834817512734735759665357153119595,890303139455925439943411578415156943611585298311197744009158339948,154930503598887012071682516948090729995470359506285,127616273308297364616019966694464728430,18957016480498169937305225302753174306293034352,69453588510943372952316751291828536133001558078783588504153279309547825213326543503316697770086215025,18912414990098268836769833739202195694248275314,168831510005392297198487480374837652851,168829805926434679446998335178805783924,307099185567231137059974517,2482868979834817527239484105554697228922230,1366734840804053956536848591323131523083639,418004764329516292669824057387853017606494415849212594046418300280,86383317089018388781880943717996020802930371140545404380392825,25742245365282101608274229782443188534129134904159411369559301763034459675432882285946,319035328382785718629701909163478035835,319035328382785717596089706510765469052,2613538739745424575536073674415366086274429,2613537410111780607009648099431765003152766,2482868979834837287132005526419019590282625,18198791155043970090847212849924678577006849410,20609315177739977335663222858395011,18912415001397680326887196555067557112033062276,2744205839009599254860468527204586223840645,334986064332190198009783093477090012550,4660951425691426174199906633269924631626943154843319938450441142771201911226210063925230920590672561115868551,25742245362567230732749925616751069371414732240283684882297484529953829103173727694216,2613537410111780534473065418492716635270537,27686055507051353497643337306434215343193212469590246102645668544978086904710992506251,15543233663906706298131951729995677820023872995722187904246819165672548048287789493644,154930503691471066508424861251099752932463328112013,154930503598885018067389929319668626522019844074894,92815702692438564340275439507119006247626037833103,4660951431434461229308582177283038733280761355453242392855940000366311294910667330359741107257515158540496272,257260509712611030783145022306616912615841053313934035866506971242466434544308813862587274364491364306315421335773676092019289492,3833480324039027553545609448948754558203236063032359419264003205932176627878976074793744951888161533462017955324277927328,20608641670651528183961229000453538,8656295122312965680621233551237426488157104039891994127780,85079354691934889110455975162906291624,20608641670655512716736335561371050,128620708268247760932020352480957373931781309738411,20608720898814042448316414730448302,1511636269095685677346429379576434989287503370250366385,303084592264995999232014138315215383986,92816549630694336121144476468976583563630072638900,2744205839009490307674677673896842903825845,20608651564500434847111526867185080,3942789424098831317099824703447984595142420088174474995791056191822210065861586361,2896652329409956461077898758517983196294586,418008580880991073283141789010826659569981981391341247747705417149,2896652329409956463496635949593158105509311,184118685592252824228369526540875181504,18700070566721824959328690927084804566151947199208629147684173947103376081197637676481,229788842376056305438675200845265998075423926063229489224060769982067614264772,20609394352709459542370817854025158,20609384382689369644334180046220743,27180944515380376043554982240300489,1607417235671452225333989286804327090411918511132749258,204721720061867502451928855841532947915,55661398556079374218665347892211980277339015806491204486824482500766215633,23773977372918475013781414396018787143481667026,1383067056912029783324555672350258469842388,3268310416200407090720854355413,102048118714811855420618660949636093078001247877502732866825690,126327752151770263622569353650016264629917884207762152442284817655010682593089385626971618,51428246223550612698479862887328663328888527451748052650700260,18418250380649432011517205115317735,61873882964606824390424917518484451093951960090552693334093288,92816461004877634105476626531238744221578308103658,453161253772615775104428006783807245079026801480767405993223567152813947727426515365130612956939924349184427230866923,550804898609113782820620934596663389679216038837857777,4660951431434461270053777856037811588847263794790839817755072054960493122106118094644279107085931097620590070,276214968050430860066375541986946040913759169528779647175579193200012064578154570614469131050370985741042585814300198478119284223]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 12999190791813249946424736707131761511489586074489661785043743251065733283376042475709620963404869465580608218501467339251068758321594484811360389235139794034563074690137020340351166324300111150105605139645347007151138385723775026886947464248723763427242837523787729955366560823638960951382323502108762860942152440210338471896785159530462154532986730255761972747823050837114432417418080483836630671824735058009650724240312178758565482535175417204839187408387645484354613022107751651122272843879842422874510367221299948877802884672257224621490095481765942330322056048837539594343316222161184053947326350791330327221416640735387560409529972471015742185471248576243069392933341016244466893004510368857781533756799036928843378756582815199788882435862711668790213958608254804602632087961184136168650358984973066078096740805444915138917650992838506619626434942249663753631713000507766054818757087735981176691606569329225300439110456656246045696476648748470620938206228215527459030982887833735583157204685995794881839423561087895645423824341697735955982799692235216599435482896467274774282063974673244550450580737606412860792863576970355814979451520795808665428510130978187207540308542979757928093553841852700023850324807324026297305234733503885455988839664128356497823586628131955453497991113278268811892764303504796215043276787984383987478382459009156870086166381130143420324817753147574746130523425339515711238726211317700554568151013304098233324604789556647077868277826083556440548146694571899001381990881941744002818801710340707376531031560553876167310172195109994297531670427943854414799954802402565791705169180423310959666726997127449067965303798170788334930247995910591669238278529825978525898399249887040501969220506798980908423351187942635300703743620102845936994562344057216184269410861786637175442789768581887965465046484768746367758880405740519445199684897593220202958436621413283224578236658007064857300531646216603224502242315080498220708887908525096449442244220244408343359909739186647581597314150237139103528164826908130655369821993124195767066688968495264183509848471238496626486057967486416931725506951195182242027177945815504901624820873255532846395009085257983912110585120285176985025268643906739688248273354131406798352999687603394783922581171131860806564481533142604382090706750392664177654816507449080919710999319202519249594368864516443263173937150888046002737031776388236933481241806777497566656056872971364422394371089264183582606046433258165321733399207517387241707701913946237191121816438436414203885764650371360052810346498797711406099416697015041143091115552354029368131136553544998196356975179623150906689005476386465316009784628907674390331400638701560733128394157987141554201239665605292772444067117414110205102335641203562389967514788090014002032468371754825085952898156213679745518285709784803115909989018342476016743380253974564022622414289149264120857936349014223228692846549713833919486651592989227041903800408099702721292606383662464282632637609609894611629994984802551231944240613119597518757007797036507590283360836983404672223726825546673863029925734022921639209604599952900533905645487103959100776665072303808818181279800964369673922462580452254006086069700849496701787547880778188917916407128031720547044022142427480386176131071973145153826079967516462421064814004239723804319430199680396268822001466293143332547329424821251374958442014900764608225604657446525094835697090748506325338849481851079113267203044815359556636772467738503569919152685235856220820106206522753255794006746634520650042173070975480257561433719943393912176741168012779944731339870553533681469923024173757083855688)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [25743386665487092936660632825839528758311602003760461961445122423570483009489134693921,18912414990098268826866313424919153495055281701,30600177555810076380494077440174016311522116201137059850540839436572105967831280791083,8478221253774656678069561656238288940246021849265481895788044950307891761533010752723316161752620,418008581175254163469861354028618872214038470303754620244555345453,69453588567981374936155181280629326172960440229910897327144941674335358393082899299314350814755139512,2460580106147307324125398765807044523710531171361836587868469958904358837600497596,18700070566727015342203977951529382819365364430676333309190791675770647324787787018174,235901223100485800554638017860893241238084290602787681487146881103822930694218022390449919297264686745968725983941014851183054779373134292893395221383896983845868777471]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 25051406415067790452819604738805928182009466318444936550845095991016616905361325337958146638671418211782464887367469636362267428774990081702754101881883443444584937764009176049383857375767793123524813524623699975366631854262009503338721643032604034613730140851329564865142862221108433881718755959402638525141407179119932203165918311553475392191465185827039458834118587671829266452324990846858871514829805606736197035951754383298317626763633512308349765591100888908687955024927676299858264374147759074038468252061918152426928226958375927456080019882379749003418756755991377105469531877763029372596803255020042470881859976047048113593209308904178716554574262677106049185978793279915594146844462747970102434556625571414541569975411373523904462497016009690078956567448897517964957654243899770145105596330065809530499987872708003279420714724152109504814234336995365127518087043408894991665469094339913000627356135243240210581552026692667596812262465013593888119736226960053590125279908818914466609945272196217441709253221935601848459402819258256934024971673532549954438733005355274956263509755172646239376217513286219701295887243499461287580704369502937694699636588238007155405547316696079918233724568597048105210834522940607028575281572819009539677249754206955399360899054028780050208222145042668514379486436439517712063548206260166707477632699759351200632035928286959926713367456265407425380256703596584375916138564464020425672308033076355512469849150524612424590228478965556841820284267273272528454336192081882795960548952432468474618560292098642713532634437425820778718532901977112155100199593542827915406581434453813842200794069454699270076552003959781236765202922539704352828763666212807369674971241220305848961274197521858099081120350519812910999871286995167588985057043263458946060320675326895953668312943062183983152683679539427872099200721501029057461834168225121459009001450992058418921636440714193354039718158970838183765199750360471336483655222893382061201908342928617829760431327655617507417670209384135544249791368953981095150518073652621202897076524547974528040718237037855817519594424436372663904503550906283595245576860917414437206734262015936584244695452341688727106891374914417647390310054814977613554542874893496041784776492738649048254779248251948659558026586108586047389759434443526657710112722180610513232642149150813499690972601907045478670089742606234539975264088726272502124809761523787335908529923757357809273130075917159350667762525153408733640571238150213568419307214132452495391509790686952724765273535901368108898587592902321904888187667828253291298723227291126034961158009736270968004644274620018130672001949091529212615536129468325569948251282711758009859344823301318086865426248264891127991526767750751941509086670330312340247528199528476771429709704083773184450248)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [34401264517302033945717974477582480,875470699572703328695584330401529242174381942580930723024636424352,140913746226530035502874791130062500173,24770910919169237342469919486027942740312112732612180544986215263911150119859543355733,1383022529072245181517035870237192733569367,418005567823115234656488472049728306634409264464869312763661824345,168831427825898511105350089822081429851,7780116269235571101726907855476327612257314376585535725342034966283683199653018820536507408030727250078085469,1034939117892414145272163288115025505401125714021665270481937701545237020542477338044174283102,92815702670642551281614788049342943470944920023392,38182514079266897582841091097427235713855027589844986124480399270393831076794090400623764710340556863135356662168,38182514079266897582841091097427235713855027589844986124088062451903159515461443100499295399753323943063451709933,568956687348462797959421701409224375900094613454065839826137655222218557069374584488210829369151636746751]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 716512683258309709826106120164746680944451926953059425591287320187464048026492407939907061394950586202173461474889682400021137037739602153879463980833513780148625861912539872935530116677980612590014938497701310515996187518568683497358770161677657251193410476401495244210274995483273366170188726177036635939045235489024145932770887029650719341128509680252763270451115168675922436920753872746535468681273348426936783860775797686693564536858280494357212357525953070028120213593290875747118040097531008613729382231139414637464689018123349935480905617196222960360791020234125369029304717043382521837465075437827083216429919777926381503650486516826714816979234022358156229295730112828407329628215813027058864656517061254143513632969611164819822579236153319242481991878590445058688539811033115495884006643031007007166088055836497173542324956015904313915929747056089683141225928355537995401955608378582847389719968085646689285777425235716514147330304431446212463823070581473668831513262131094998847781205476960195391816546571735636013485851416626678206817188136461406742281098562835606453059709587406332799914301163898399581306074063006252314363193020766911380744128886386067575598945713729531558994014108983996743354204409177492326233300811657575905823560927278194756252391501084778479418970477569869309700939922553050470262949504066370978158344625919347569401592406341566377500123143698001808077550390443280817076856670976538618750727680962697477804736284848930362827414695324865879465581005185306429947731990608991050719624899443780712243242311608704786342965777608630445198645226213685127426931723873132517982407448180578973101857146739789190393936242081785570990430539620766230710617789413916692398411323123265929415115898130790387946986258487008100600121964982789889555584860948975837802058944642186233127820342080664587575531207121557057360940168661049393029927639379829992040354340548990986998724517631475436187431187211929146934509565196622758747986324957719862892257324882768651279011774920543941601050578056834258392408924472689355003288035900256840969879706631761461276170649375275324265857527697236786601592963339721913390229294319459710498133348985301702317832171751295062498618784355375739644118616953492855048753167425042652327241303646029029730830377333269160073736837421202321197374587683058067467352615558063158878658852294952494466331837448145049368347129717892291256731630833993407884518476766729894462141019483651237789935255185941113982004509437492286435492030907507188543901236654166264446987252473501699545587024865718561103611271237686440623573503053263254518839322268144064785655347216501333279067965202999393822039294679596516893110004167230163886675343063399643356478380966096890246113912722832019588683260216286459124067027283250205806212482204861194215727003300143496538704294790451116334723561359749135300864289)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [94535325958597727341935606746618815151777748392593119261968793806012967803972030637473376930388922034067760607605766378550919458449042551356,25110761091184902729000858295780239305596558661336339057029696,69453588510921987506745849087904062998495411038255609706890028961058793741658969358224585994715378481,69453588510921987506745849087904062998495411038255609706889898281330646791199750385975866756526355389,3833480335763007224485546082273006029365753288719805264442662395036747966030145125781972133917686631746378374763933447152,453161253772626986131724612189478942335230942498926563315132091794145872722335435728943453015955094489510476798604287]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 22844943351980456506167804794303083324126804813902697326292618491353303217633505758991716604800830710718907702386432696453029475955960157005230055967468827569386205124964252177896967358877896968062071920785041166355762012344589512811032187300530767961079740423411417131257786348125625689426243913219743304811147081901223164335983328061626745693296255995780186773868671424361308588520460145645947565840589422874092645894271525576439767147227929946965342931948178610466855281995458686457738237449268068424406659052566460023718739948093769396235906038033189523587451794463085915616882556961286422186039092004571346212676470698464996673880384834647492306839139220995079858508611179956630719657909613550496197937170212752365831815793409519654736440000034585475728141513274866782595675490414763337060987995088392828813833308253875245255849777404914367521106789344734589939371910617061462851359030563257912668255187112592558367436637939004952480997490868142522364802570302023485198119771237621537270114385577486912671755362963834650423570729432638500324941932844592222747660981942951237380842097279498338104774019836008105720759275004978554560178893692642339656401851101262263711507594524027899609059479138954600966076333183754659225673777316496160122004476519293764384468495097084479851089289491182635971202800666207024296670069715896786151346854549465055151429560233284301885388177145014921418845292962254090841282155877861184504878418676352270678218266156971481382452785851817053551308769421925400690877276312922195013141224503527242262481177669323431986774277488892394810191884285475754183083352794460502295277100494341131538560864382802158591214253141495415584026335452159010958018171148806877429042717440295810387583981813429958395361971529529870591288920752721769580655752065253907170677373971512968628699734529802054048356017928096256966434229671991691955173333081390564619016895814365827088199274715976357651206875153562930819577483432415441632707042476772025787084691841419041469211121771242810750502696742759605767449044313241096804315729776918773469190830129223515025588002621502054918959340724092238666233335279497960151260544217933367598565399981561052409607259788094129666181712192804806724975524673787408124210740320386905964400826585836737849929619981507619892058318965988793368631201106033691674398820601088840417476040293675189398424018022363034919062294701998965591347811653792854650518462750358388062064390088980604643746820041827317987022132225314978481916771667298735925238519876452530619205338242094517056807988715453130304294971538091694357762654010212601693733602047196223475590705491112710094311640747838162185447543965719865620466202028740903192691066297917588735489614423562424699022019725033828017890421272781164451117870410530931801376208225071496611295331821155945853)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [8478221253774656678069561656238288940246021855255811731798083286295244969628875779538069672277015,2749651686513799896847321573751430836597786,184525911754837796165307134813251882480856972145875,229798340392358735064496792949819114738280345200400940449983630101987687773472,8478221253774656678069561656238288940246021849262924000297439934221352568400896004501855333889404,481307696492061848084331749837765043728360201751123642537409425830059004540287,38182514079266897582841091097730792557795787038789605864929197216960791964139013588453037153511382635303854519758,38182514079266897582841091097427235713855027589841694713238908970686686576632303086181692037354974764936953181690,171958756229932782502737059564317519140184918336501366165880701984866307907088081165058359319035460199103602930467080649777985023]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 20588356811358042187885620461350132416516269358981856373819875265711267308116386193351882141795916342817224135503271425735847564646395044427287156471950107367383711922630529859348669662587539500902468426807030078302140933124903092516738161158672055990532589370715690420210184842892838069184299843080106874107906732286283184562897087947149118343851731952266423897148725379157076893081164619282521739733885073932950910870169430340817986831951249767668497286276154506926527601761401178057005325295824178009889641801083508675574883598136895434684177630465098605100012052708985309837371782175231247442825404236655932523194810030451391403616247969055357538190987627220226594667939938192289704742088907507561625038103773978837451940880239802708647734144007216177679724863275398128807457377588825905269019567899982889520583233992879077643191177105093496411005172275751695960433867057070525388176949877164751340897440432763595928535784641019779090379022678984630441747337922511775113779030671332519933756828841134811509440771450507544373411845011605969839840013355730047849474192076797843173101389806855732871312503022850034846987167016015021897014804538380593652826011900815148981323698009677571053700545939834739401637292529607953026516692398176105757573917485174537300854627606362186933297813595308220775370208069476491045069819119829105634444942809868753508854160620204828900624257666213390423248965656254380465152044748289263567115714378238654911758427393150091436566666250592479166960763530734039238211930060024667568737014324647600539789563939299601598720288882781718908181826767533619644825199526502501214586647641679782989756380332947323529114989656115762624990928351783118607308812412031288881186330278559804012302010477928881553065500224110068287324423552192753377713891301347170960027574714973017139463794763780364796260941764929139703049405778779133393228270219162260432863538823847178920259424864681540046709735879543673252993731136959990826582969774157980781730005411581620619164863856924301182428313955722498984852634517019079587139151584468485478841742201302512217774652830821850790117010277787608156084971268316180132769567620861621683577612599178175747867821845720136668643159334783440122312860924741404007566687668828165551098021901901406025934119553792271004714548774418894432993490973552382903317630282074239117743480042880132931571893526303551144940750970959784903342521626784289082180288986863421238427359446764393015136393420745590364334498068252207172518037254347252357816787545021624046403507004331405125430085399908002732274531724205911367384389881285643470308799753879271344511312103174267019383999593836848284797580153537333695324943484280795433379267773099971860403443768932297138788778880403036267237495800206730648818606075211125871026857281552777548)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [8478221253774656678069561656238288940246021849262924000166760206074402116435921503416753718409174,126331030842768583413635837869331062969127595277961381264660486456446407917348059086960603,679492307441484207202871347809927675830522124701906909,8478221253774656678069561656238288940246021849262924000193994094677387275508030123842597797607413,170161792854883598031829892273407670263,8478221264221176587504637022508247779625455869705256585745138518350814546388358608398013113153528,69453588600573950557506958660924457187510490806728398737756047249584490989671781864307434034619856894,5715926698200265125823679155465467459700637980548972840832781719451647]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 21877414818922691046438689490603817937846793687275128735675760219120153642092972972682566720793186067394110494906816661241368584457082851781646607829298475467484341391730377790301504613028393665580921743267449235245091406937899112871967676582682937695543399180593073926818697612090350113028542349045857758720386798923480572374534510101145814114979160132723922343080612533605155469349493277085738759494509816152220501117346304803508803383854091935987153885838938044764845753982992683529635090811867933026052470167487535963978093006145729755061469067998914117940217838838102257745772694112032330200721247759148630793314484320440951566568897480842149975149114490265069295145073158508637296731822100304117751849996159832304401186326243567225764688784492097562581442749203646476082200181266034474617857947286008991557499482306053107481300631281914843547942970889352880061587972063631008216851036015589096171591529922068569172652681910751240424439452496245894562060366435965313637048626904315698458024157043518777994700834806761339849685929452818588753841651234400599579225754144541255338610067539814355436686436090591027798144556858849505203214228048298408959594851193152897294114020490421870595950380501913751286000018376003510439797221003617065714349847170000776897528428441277684372137786755042067099128115865274623734494678241272236358349423109538429150116796859315526648481456414830173474917809097544329277975833543548255045088376788149047886914062930873691021928952394899418595514053744729631303571492575593335627671690516518251887729585922118253407530697233756237664760931083266484327365682604987400469065143360332593305177957619909134978598461548330752441135414566169389365290984776945073079244457369211952684239474012668707683438766825993970088323002197229355261489944863300095078935365941126328893512113983047263479338648305589824685458104416943435658651702335586677091728631478081508874160924924605495745327462363815563985822689686951896086632047436421444718735354160385516648984934642648643780932584777071117633483360853685383937162345156666643770453366098821600728779483422172275129416875821827505852991996639726082701561911645589702039212828975917400890714459548495223544942694594620952511736315615274098725704363587748808821494318689258631283802468212866984339279588449891534926183253501553999629189650041856209730125420109052638267617078706605053827208448179941723668945581830294899632713640116605811380991308391886182633981621005801425403265969046399309086984902470843931657756993961275510546640850907091319169346116831169219389899786800725405133216367606342711562505684198724035608352708302562674856330198492306578780624685535543487637425268506228711414956242855704889052076788250267437814812813261051176537411975523546072377148893946609306358620987686133988305040203400772432490927228077)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1034939117892414145272163288115025505401125714021353027364106470468066663718496552219557607446,568963797081472921655261995728110084083674406823214066972450894145996480797347492414064146382446756214919,100622011561272323845672303575110690174886060039326529445447182241070153695722070875674552045314095384,766340586893949298837911015483728260057536947623180669,824295518709942871472645505098275398411764038393364764524249024853001077171596090410338896459893571697079,307095494651040554556111288,1034939119167624095154374636536651340286310530969879954314590724987976618303139918082589440443,94535326080629044411546213503772474190183798143063160940800594831173599418104419455169422125885745291255227239145607183297888663994445707775]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1212776357296427896927915357787109230563040443525089878683129324669811451599493161378321930504316091370835516305555373905717505703253846267528355141937662950614748011730970730464099791412223679723822469758518064268515161318272516876107155606352608502874489089219185043105797180802705713362565544924198423186307509638385528505149520891695977003037859776771959956194166226248715570130176146151419534114343826617160303991849174358087480665316233392301990079899149040479389281033755287982652062399013640220564137369458415207331096094572193936481739672895006286310150781095288211791223175228275488650524207967495282359285035318567424569864407283983545138527164121619273114387189220367468353173941047482495356871198320997794564880654889491857322279200008950479349786959727602914475684976078884734273950264698717292150897483204219385609532571727581700844564460425206351661053063103583114430389638501921911731051435564465920317785279663636286803234807362993746604767111409007771874649361348571765641972590290488910956888870564039252553393234409620215380547734538501128599496392206265809903938816441580156435405612783036266789329259823767698963888977569392189672663654975167866222283570733083711866484061335103363667159167139397338075708496330743648262878404974794317158243699883050576733457676157466165534270116530167552966845358473254569334487758762053574040886217002848496320535853779885577958991678369690017908260278930991838699570843690734118817064074957375972922593027020190590708489896468039750193788227942339447417738288409513353997505642817255118694360103286857804825174356696367839224492673762893166645483755685229264790738671186508595236334279385921476653281732538510392582675112853802188403488385161116357801014609586744621082156229088905302883026022018629819394830093122439696135253609296965459495987583385364252471288752203406332317620855069516137821214942729703569789732217620637911544844624953704726476911205161372515548195235731254030652429578682965757000832729092427895691643538548595928422802137731428699461711360465774965863928792005206720264519079366962796491801780388244077981590091541738388929076883783672207657425318512170868989626585898289462900605752466999275711663425721812697306356941815942831189384833898617037111711961410893744213409154212199068188089227592337369390481900517953756639898643626522115163314571645591121948089338101998372690363094651277402933107276289257573268677457441116191782664477660246923734466713454862361233521059194271776019669488791858165541187725135084522014663837944776161695206233536085648208034293616278577221455193517817255442847957774418717152805534081099488398424109903395740981189572229640541981553202848858562876795306213548703825276790855753103406893504759579149479261597380404309157246691557855087830521740700490426396605319009)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [2308629781919687460692981848992886109256205,12282960395663125387916646973763039684470952129264774780222856009904223059734147466798372118182426,6277862087835768151669903433851322088707434004379480635932,1034939119167624095154374636536651340286310530969879954314590724987976618303139918082589440543,100622011561272323177813172009066821095186039842937034999585576543438817220179820491828990538739202991,100622011561272323177813172009066821095186039842937034999585652773335958835230425771229561846459644892,1408686130622429187626864146515445965356189738684110265103431279245557505092824922016174949176204759159747297324362231374885045779455]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 497028495314080523440141272389207430919198192376232748436537743548795392621158831297941233773871227752973327212621392715479961117554767319850596348516541723675328193948471235371720894696890568066169525857699776218331175026034255129590603601657638248104086033462533969521441232290226552049794128689753652954003016860067082342516445632207186581134376984024686437917105762768806681566315621067232341981962911021661049436573131040728379838085255889170244555433106781914463868227202812380475378371103954558789459545395249871418100412326326463586138990569578877228722892641021613771435423529017940339476902432845439603497552593412932894894718926910739216340426165019525681522506017199483240559053981791707050280743450712956585160629444517052900743086514710254542827615797924978256578092273075598331070856669915902297984716361058234126642349594604696803321283525496244784935452720713437379252061882764513762355391864555217392539146381236001810204296215161614933257122035228325145966560704428912779553641661836343728359303639669746395587881561408255882815369561965786549614098734284979876384014886134159572409968224124358866070681597176721939594142120092124219124318121206586779268685461788608687305824215699911782859679572541284146831983843094108359671411692372104487116407316755042166139860486638411110436149062209164679811121905729589581271268454724986166791164216970615847872751607096251346819194333321713700935211985599308732444403869633200908869736591681302480782771666743893528401634828385649362925591632304240144898661288656675153363969551027284764862937960608678941165549276884538209678319475637820098697696652482583732653228673170674117451613826935663738562962690772501427371605110948322267520831698151076100063498286322755031480390909204167142397098778679836512641255961937498864407628084840646951181482147935801710737923866505541296656475057307952316233658175870843703430216365522681677934470982665630843310004555958856421549976267350795701189988972838275824183292086415111653482918451819680426022351865215532934878990584898128940045137727200879727890351120372612589879378109951756962135519067974265817273109245655063743131949739241930821229795948067557034816204176096216133810280522048736620299165947395201556577467631344507228824548134362877583040852813398393499720595929692859892890677391061567887187479794680787394248726128815822733659427906276717462492861867974826843749897358284891944910851652162089511845491470890384706069639028585443090777673388292092354893886343546917357175893018497019473922585628412610844238833244153325629172444714733762285312151660990697676863159239663454945767534296222255012176271423939579184941363133054567786605011073042471476270905164376874647869557928081714436426991972822476802580472821102249)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [126335341539601336092793370131228699389785853762372195721778225239010914878185679538470356]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 469 s22 15360 (Replay.Compact.unpack 469 15360 1118661678564119402928762977280934355055606413129194281768905375355359757008221872797560106502838742546289473646837687587490319502863766082838012246533865372412186247338076031778376311290907368261484888157458635897485897946527657227883190265089092727162822285264836704997424739203354805427730735350246151075851794841443909309821730379080102196482216843892662497996190330599751666814344468668335315257736363623987524143298606201065557052276015657676853633361531227239567871486813335828112432518528104814963554606996369173044249902957157737052171873576973803713324219665073227721611713876207610292302223496209754508677202753160910637953514594769004241772392843147546460903959269959455135235372815527263584144433584644835333286440950528348859985407344316203976018021559378146106026035492014477593268134023929854139044560896586784877025188021784570637734302390291691935897165365488865096376331624941717006297654052600805477812441617967551357001689176556240399875561025356014712822967042671987465176606367573186971214118955949898235037858290042392927276260105406345164938037154677195231377008359882565710330992656013254119028456714184530374576315949952108944280180204084125788941900012155970185099006409242254558567299260541525695448884461252755201679827180091480138435271345187727825339689650078016147993364461086991782662973494413987385121620750467733348577205383178059164606652510249465743333253786102799654119390930077973337874973584100453911057820904167502362380338538972590536635082017953781491326938459966058906593961271517072248512426591027754527380632378649124907695482381320551685006054862844614402192637647180771842458487760230229878373183591974706331201121260224665710969120177584563010430577442954471572867573546468138748412433537341054619106678418887875870423990445542918135354353500077098963048222545448145183837207719097058242143600106208175023744876189032724493217623522923088651407599790093569516097158509094854852012292183667307305009542837296243457358170402106807218832242598629665237359077225578138900403118503570617741194165166112074132571153200314166463430563457904054418561192425716641338561227894109312216837782490631144354724582712160607674715913642693107473599809159323962119654782548909937113208704468067865356276980697221956348682938382264814274000991143332434501679512764156221417774689734226468819824074191789460277006449769477154527778372438262124596892323427984576069420902280420362686254116123161456235700252593992242807061639829177337435648999006837466814636513884902132756145922794149239864971231920)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300090600594160421874773062327418088348153718428115092766728 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15828
  rw [show get s23 15828 = 32566525313674753300090600594160421874773062327418088348153718428115092766728 by decide +kernel] at h
  exact h
end Q7.FiveReach.Reuse27
open Wedge Q7.FiveReach CertFive
theorem unit27 {f : Nat → Bool} {x : Nat} (h : CertFive.Valid f (CertFive.pos x)) : f x = true := by
  obtain ⟨i,hi,v⟩ := h
  simp [CertFive.pos,Nat.testBit_two_pow] at hi
  subst i
  simpa using v
theorem coord27 (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e,pack_bit]
  intro e
  obtain ⟨v,h⟩ := recover x b
  rw [← h] at e ⊢
  simp only [pack_bit] at e
  rw [e]
set_option maxHeartbeats 2000000 in
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300090600594160421874773062327418088348153718428115092766728)
    (b1 : f 1 = true)
    (b8 : f 8 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b27 : f 27 = true)
    (b49 : f 49 = true)
    (b52 : f 52 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b72 : f 72 = false)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300090600594160421874773062327418088348153718428115092766728 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300090600594160421874773062327418088348153718428115092766728 : Nat).testBit z.val → z.val=3 ∨ z.val=17 ∨ z.val=18 ∨ z.val=24 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=55 ∨ z.val=99 ∨ z.val=105 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=144 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b12,b13,b20,b22,b27,b49,b52,b61,b63,b65,b72,b76,b77,b84,b86,b91,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
  let p : Wedge.Path := fun i => (s i,q i)
  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq),adj⟩
  obtain ⟨t,u,h⟩ := projection p g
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
  have ne : s 0 ≠ s 51 := by
    have i := congrArg List.head? sh
    have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i
    rw [List.ofFn_succ_last,List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i
    simp [List.getLast?_append] at j
    simp [i,j]
  have incl : ([0, 12, 48, 21, 60] : List Nat) ⊆ u := by
    intro x hx
    have m : x ∈ ([0,12,48,60,21] : List Nat) := (show ([0, 12, 48, 21, 60]:List Nat) ⊆ [0,12,48,60,21] by decide) hx
    have lt : x < 64 := by simp at hx;omega
    exact Carries.port (has x m) lt h
  have full : ∀ x,x ∈ u ↔ x ∈ ([0, 12, 48, 21, 60]:List Nat) := by
    intro x;refine ⟨?_,fun e => incl e⟩
    intro a;by_contra no
    have b := (List.nodup_cons.mpr ⟨no,show ([0, 12, 48, 21, 60]:List Nat).Nodup by decide⟩).length_le_of_subset
      (show x::[0, 12, 48, 21, 60] ⊆ u from fun y hy => by rcases List.mem_cons.mp hy with rfl|m;exact a;exact incl m)
    simp [h.size] at b
  have hp : Physical u t p := ⟨g,h,ne,fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 21, 60] by decide) hx))⟩
  have result := Reuse27.last (total t p u) (Reuse27.link (t:=t) (p:=p) (d:=u) hp
    (fun x hx => incl ((show ([0, 12, 48, 21]:List Nat) ⊆ [0, 12, 48, 21, 60] by decide) hx))
    ⟨60,by decide,incl (by decide),fun x hx => (full x).mp hx⟩)
  have b1 : total t p u 1 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 0) (portPin (p:=p) (d:=u) (t:=t) hp 0 0 (incl (by decide)) (by decide))
  have b8 : total t p u 8 = true := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact eq.mpr (j11.mpr trivial)
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b12 : total t p u 12 = false := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b27 : total t p u 27 = true := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b52 : total t p u 52 = true := by
    have eq : total t p u 52 = true ↔ (∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 51 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 51 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = false := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j2.mp (eq.mp z))
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b72 : total t p u 72 = false := by
    have eq : total t p u 72 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j10.mp (eq.mp z))
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = false := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b8 b9 b12 b13 b20 b22 b27 b49 b52 b61 b63 b65 b72 b76 b77 b84 b86 b91 b113 b125 b127
