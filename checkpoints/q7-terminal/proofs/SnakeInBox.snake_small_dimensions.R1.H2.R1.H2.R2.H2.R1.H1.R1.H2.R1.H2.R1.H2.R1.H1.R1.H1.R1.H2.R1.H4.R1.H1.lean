import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))) (.fork (leaf 4399639) (.fork (leaf 643768717489364360317315907589) (leaf 4342021))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 18143619719177) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 18143082831881))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))) (.fork (.fork (leaf 4342033) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (leaf 683387635040142859982180859908) (.fork (leaf 48933971894293) (leaf 4325653)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47832447000599) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (leaf 693292363247137775041065943048))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 693273020434023940974270644232) (.fork (leaf 4342041) (leaf 4374809))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 703197093815532109814848192524) (leaf 4325661))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 18144022437905) (leaf 35736342749209))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53328528793625) (.fork (leaf 18143888220177) (leaf 35736342732825))) (.fork (leaf 53328528777241) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 70925010083873) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 34638307647527) (leaf 57727112224777))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4276521) (leaf 58827026571307))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4309291) (leaf 4358443))) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071037453))) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4292909) (leaf 4309293)))) (.fork (.fork (leaf 4358445) (.fork (leaf 34637770711055) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4358447) (leaf 26941189365801))) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416605737)))) (.fork (.fork (leaf 26941055115281) (.fork (leaf 35737416605713) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 4358453) (leaf 65425170161715))) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 34638307581975)))) (.fork (.fork (leaf 65425170161703) (.fork (leaf 65424633159703) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 35738356228151)) (.fork (leaf 35737953558581) (leaf 31339772813353))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 31339772715033)))) (.fork (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119897) (leaf 35737953443865))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (leaf 34638576050203) (.fork (leaf 67624193450011) (leaf 35738222026797)))) (.fork (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (leaf 68723570810925))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 34638576148527)))) (.fork (.fork (leaf 34638307647519) (.fork (leaf 35738356260897) (leaf 70922862583869))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4399639)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 802244386511814691661852196868) (leaf 4342085))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391237) (.fork (leaf 52232641437767) (leaf 50033081294923))) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4292939)))) (.fork (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (leaf 4227405))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342093) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (leaf 53332689952847) (.fork (leaf 53331750412365) (leaf 44535523155985)))) (.fork (.fork (leaf 53331750412305) (.fork (leaf 53331750395921) (leaf 831958574674898568059919368264))) (.fork (.fork (leaf 4292945) (leaf 4342097)) (.fork (leaf 50033618231379) (leaf 836910939368709852820780105746))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 48934106603603) (.fork (leaf 4325715) (leaf 64327672045589))) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863304062557166928214507588) (leaf 846815668756404478286534066198)))) (.fork (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 53332287348761) (leaf 66526426882073))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 58, 10] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865689))) (.fork (leaf 66526963769369) (.fork (leaf 67626206978075) (leaf 52232909905947)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725718605901) (leaf 53332555767885))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 70926889394269) (leaf 53332690034767))) (.fork (.fork (leaf 53332690001999) (leaf 53332689936415)) (.fork (leaf 52232641437727) (leaf 871577492225609515379708264480))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (leaf 4227425) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (leaf 124801751228515) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 66527500754985) (.fork (leaf 66527500738601) (leaf 891386950410734484999266664520)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4309353) (leaf 4358505))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (leaf 58830516477995))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68726792478765) (.fork (leaf 68726792233005) (leaf 906244044492249402425136169038))) (.fork (leaf 4260207) (.fork (leaf 4334095) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 63228563054643) (leaf 68727597867123))) (.fork (.fork (leaf 68727329415221) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 66528440148023))) (.fork (leaf 65428660084791) (.fork (leaf 70926621024345) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4301323) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (leaf 68727732002875))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4235779)))) (.fork (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889394241))) (.fork (.fork (leaf 70926620958785) (leaf 950815326183454880137596502112)) (.fork (leaf 4391297) (leaf 955748349207967563039883952259))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 48, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4571523) (.fork (leaf 960700713901814876047806603268) (leaf 4571525))) (.fork (.fork (leaf 78624276406403) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109412615250051))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (.fork (leaf 110510650499207) (leaf 110510650499205))) (.fork (leaf 114912455172233) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 113809185431687))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4571535)))) (.fork (.fork (leaf 88520417992841) (.fork (leaf 79724190703633) (leaf 88520417992721))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))) (.fork (leaf 123709085196433) (.fork (leaf 4424081) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 117110136283269))) (.fork (.fork (leaf 134704470073493) (leaf 1005262323854377006304043515926)) (.fork (leaf 4522391) (leaf 120407194820635))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 88521357615247) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 106113677910161) (leaf 106113677893777))) (.fork (.fork (leaf 123705863938193) (leaf 123708011454609)) (.fork (leaf 141302345244833) (leaf 124805644050563))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 99517413499013))) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 4456871) (leaf 97318390292525)))) (.fork (.fork (leaf 130303739125805) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 130303739076653)) (.fork (leaf 130304812884013) (leaf 130303738880045))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4489645) (leaf 131403384971407))) (.fork (leaf 131404458745999) (.fork (leaf 131404458745903) (leaf 131403384741935)))) (.fork (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4489647) (leaf 97318524526737))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (leaf 132503030833297) (.fork (leaf 101716973625397) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 136905640845493) (.fork (leaf 136902151184565) (leaf 141303955857593))) (.fork (.fork (leaf 106115557138605) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 106115691307167))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141300197744825) (.fork (leaf 141300197744801) (leaf 1109271653573446052925511303232))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (leaf 125907840344261))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 119311307448517) (leaf 121510330736837)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)) (.fork (leaf 119311441666247) (leaf 4587975))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110514274869385) (.fork (leaf 119310502109321) (leaf 128106595131529))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4587977) (leaf 1134023806189564056888371396682))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4538827))) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 131405666967751) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131405532717199))) (.fork (leaf 131406606491847) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 132505178595533) (leaf 114912858316945))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (leaf 132506252353743) (.fork (leaf 132505178595473) (leaf 123709085556937)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506252353681) (.fork (leaf 120410953392339) (leaf 133605092925651))) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 123709890961621) (.fork (leaf 135804653068487) (leaf 135804653068375))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 123709622509769))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136903762026697))) (.fork (leaf 136904298930377) (.fork (leaf 122610379350171) (leaf 121510733373595)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 138003407790235) (leaf 123709890977997))) (.fork (.fork (leaf 121510733455565) (leaf 123709890928845)) (.fork (leaf 139103322218701) (leaf 123709890863261))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139103053717709) (.fork (leaf 1178595087880760525202285363292) (leaf 4489693))) (.fork (leaf 123710025162959) (.fork (leaf 1183547452574598831010953281630) (leaf 4456927)))) (.fork (.fork (leaf 4587999) (.fork (leaf 141302345474265) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4563499) (leaf 4588001)))) (.fork (.fork (leaf 129207986053219) (.fork (leaf 127008828317795) (leaf 127008828055651))) (.fork (.fork (leaf 133605898084451) (leaf 133605897822307)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 117, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4588003) (.fork (leaf 128108608643271) (leaf 135805726941411)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789388489))) (.fork (.fork (leaf 136905372803273) (leaf 141303956250857)) (.fork (leaf 131407411962059) (leaf 138004481728715))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 132507057823917))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456943) (.fork (leaf 4588015) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4489713) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134706483716307) (.fork (leaf 135805995344051) (leaf 136905641320661))) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (.fork (leaf 1238016210762704572061983342708) (leaf 4522485)) (.fork (leaf 136905775538391) (leaf 1247920940039696207939779362936))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408))) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4497955) (leaf 4588025)))) (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 138005018534011))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138005018271867) (.fork (leaf 1257824460501553204927940493436) (leaf 4465183))) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141303956250849))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (leaf 1089541))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (leaf 1531963))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 1957999) (leaf 2007157))) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 137998441078801))) (.fork (.fork (leaf 99517546799151) (leaf 138003004481621)) (.fork (leaf 9663807499) (leaf 9664815120))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 22 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 22 25 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16912572540))) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 131951059927056)))) (.fork (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 17046855806))) (.fork (.fork (leaf 139648178307096) (leaf 11677319203)) (.fork (leaf 11678277678) (leaf 12080021539))))) :=
  ⟨⟨⟨(jointC h 4 0 55 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 1 61 0 (by decide))⟩⟩,⟨(jointC h 4 0 62 0 (by decide)),⟨(jointC h 4 1 62 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 61 0 (by decide)),⟨(jointC h 7 0 62 0 (by decide)),(jointC h 8 1 62 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 62 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12886237248) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (leaf 16643981347) (.fork (leaf 17046683683) (leaf 17046986878)))) (.fork (.fork (leaf 105564793733166) (.fork (leaf 116559910174766) (leaf 131953073193006))) (.fork (.fork (leaf 139649654702126) (leaf 139650057355316)) (.fork (leaf 116561118134336) (leaf 123158187999296))))) :=
  ⟨⟨⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩,⟨(jointC h 16 0 59 0 (by decide)),⟨(jointC h 16 0 62 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 62 0 (by decide)),(jointC h 25 0 62 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131954281152576) (.fork (leaf 139650862661696) (leaf 16107724912))) (.fork (leaf 16913031292) (.fork (leaf 17046683715) (leaf 17047249022)))) (.fork (.fork (leaf 139651399532616) (.fork (leaf 139651667968076) (leaf 131955220676686))) (.fork (.fork (leaf 138552290541646) (leaf 139651802185806)) (.fork (leaf 131955623329876) (leaf 139652204838996))))) :=
  ⟨⟨⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 31 0 62 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩,⟨(jointC h 32 1 61 0 (by decide)),⟨(jointC h 32 0 62 0 (by decide)),(jointC h 32 1 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 62 0 (by decide)),⟨(jointC h 37 0 62 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 61 0 (by decide)),(jointC h 38 0 62 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 62 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131955757547606) (.fork (leaf 139652339056726) (leaf 139653010145376))) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654620758136)))) (.fork (.fork (leaf 139654889193596) (.fork (leaf 2236427) (leaf 2465803))) (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2629643) (leaf 2727947))))) :=
  ⟨⟨⟨(jointC h 42 0 55 0 (by decide)),⟨(jointC h 42 0 62 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩⟩,⟨(jointC h 55 0 61 0 (by decide)),⟨(jointC h 55 0 62 0 (by decide)),(jointC h 59 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 61 0 62 0 (by decide)),⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2891787) (.fork (leaf 3088395) (leaf 3121163))) (.fork (leaf 3285131) (.fork (leaf 3530891) (leaf 3743883)))) (.fork (.fork (leaf 3940491) (.fork (leaf 30669930512) (leaf 32280543248))) (.fork (.fork (leaf 33354285072) (leaf 2433059)) (.fork (leaf 2465827) (leaf 2482211))))) :=
  ⟨⟨⟨(endpointC h 4 0 47 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 0 61 0 (by decide))⟩⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2727971))) (.fork (leaf 2891811) (.fork (leaf 3088419) (leaf 3088547)))) (.fork (.fork (leaf 3121187) (.fork (leaf 3514531) (leaf 3530915))) (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 4071587) (leaf 18859016238))))) :=
  ⟨⟨⟨(endpointC h 16 0 25 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 61 0 (by decide)),⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738064430) (.fork (leaf 25569902638) (leaf 32280789038))) (.fork (leaf 18859163712) (.fork (leaf 20738211904) (leaf 25570050112)))) (.fork (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699))) (.fork (.fork (leaf 2891843) (leaf 3088451)) (.fork (leaf 3088579) (leaf 3530947))))) :=
  ⟨⟨⟨(endpointC h 22 0 25 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩,⟨(endpointC h 31 0 11 0 (by decide)),⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 59 0 (by decide))⟩,⟨(endpointC h 32 1 59 0 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3940547))) (.fork (leaf 28925558856) (.fork (leaf 21543632974) (leaf 21543682132)))) (.fork (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 20335951984))) (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (leaf 23020306544))))) :=
  ⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩,⟨(endpointC h 35 0 22 1 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩,⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 23691395184) (.fork (leaf 25302007920) (leaf 25570443376))) (.fork (leaf 26912620656) (.fork (leaf 30670717040) (leaf 31476023408)))) (.fork (.fork (leaf 32281329776) (.fork (leaf 18322784380) (leaf 21544009852))) (.fork (.fork (leaf 33355169916) (leaf 18322800766)) (.fork (leaf 18859671678) (leaf 19933413502))))) :=
  ⟨⟨⟨(endpointC h 55 0 47 0 (by decide)),⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 47 1 (by decide)),⟨(endpointC h 61 0 7 0 (by decide)),(endpointC h 61 0 31 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 62 0 7 0 (by decide))⟩,⟨(endpointC h 62 0 11 0 (by decide)),(endpointC h 62 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20201848958) (.fork (leaf 20336066686) (leaf 20738719870))) (.fork (leaf 20872937598) (.fork (leaf 21544026238) (leaf 22349332606)))) (.fork (.fork (leaf 22483550334) (.fork (leaf 22886203518) (leaf 23020421246))) (.fork (.fork (leaf 23691509886) (leaf 25302122622)) (.fork (leaf 25570558078) (leaf 26241646718))))) :=
  ⟨⟨⟨(endpointC h 62 0 21 0 (by decide)),⟨(endpointC h 62 0 22 0 (by decide)),(endpointC h 62 0 25 0 (by decide))⟩⟩,⟨(endpointC h 62 0 26 0 (by decide)),⟨(endpointC h 62 0 31 0 (by decide)),(endpointC h 62 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 38 0 (by decide)),⟨(endpointC h 62 0 41 0 (by decide)),(endpointC h 62 0 42 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 47 0 (by decide)),(endpointC h 62 0 59 0 (by decide))⟩,⟨(endpointC h 62 0 61 0 (by decide)),(endpointC h 62 0 2 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912735358) (.fork (leaf 28926001278) (leaf 29328654462))) (.fork (leaf 30133960830) (.fork (leaf 30670831742) (leaf 30939267198)))) (.fork (.fork (leaf 31073484926) (.fork (leaf 31476138110) (leaf 31610355838))) (.fork (.fork (leaf 32281444478) (leaf 33355186302)) (.fork (leaf 33892057214) (leaf 34160492670))))) :=
  ⟨⟨⟨(endpointC h 62 0 7 1 (by decide)),⟨(endpointC h 62 0 22 1 (by decide)),(endpointC h 62 0 25 1 (by decide))⟩⟩,⟨(endpointC h 62 0 31 1 (by decide)),⟨(endpointC h 62 0 35 1 (by decide)),(endpointC h 62 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 38 1 (by decide)),⟨(endpointC h 62 0 41 1 (by decide)),(endpointC h 62 0 42 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 47 1 (by decide)),(endpointC h 62 0 55 1 (by decide))⟩,⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 4210947) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4374787))) (.fork (leaf 4399639) (.fork (leaf 643768717489364360317315907589) (leaf 4342021))))) (.fork (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 13745036271623))) (.fork (leaf 22541129293831) (.fork (leaf 22541666164743) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281))) (.fork (.fork (leaf 18143619719177) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 43432789811215))) (.fork (.fork (leaf 43433863553039) (leaf 44535522664463)) (.fork (leaf 61028197326863) (leaf 18143082831881))))) (.fork (.fork (.fork (leaf 79716807745551) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976))) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064)))) (.fork (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))) (.fork (.fork (leaf 4342033) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (leaf 683387635040142859982180859908) (.fork (leaf 48933971894293) (leaf 4325653)))) (.fork (.fork (leaf 30238247673863) (.fork (leaf 47832447000599) (leaf 693292364427837485998026162184))) (.fork (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)) (.fork (leaf 693292364427837485998026178580) (leaf 693292363247137775041065943048))))) (.fork (.fork (.fork (leaf 693273020434023940974270644232) (.fork (leaf 4342041) (leaf 4374809))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 703197093815532109814848192524) (leaf 4325661))) (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 18144022437905) (leaf 35736342749209)))))) (.fork (.fork (.fork (.fork (leaf 53328528793625) (.fork (leaf 18143888220177) (leaf 35736342732825))) (.fork (leaf 53328528777241) (.fork (leaf 53330676293661) (leaf 35736342700049)))) (.fork (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 70925010083873) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (leaf 29140078338053) (.fork (leaf 30239724216359) (leaf 25841275035655)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 34638307647527) (leaf 57727112224777))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4276521) (leaf 58827026571307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 737863646672391243276268879882) (.fork (leaf 4309291) (leaf 4358443))) (.fork (leaf 95111044505643) (.fork (leaf 95110776053797) (leaf 95111849812011)))) (.fork (.fork (leaf 95110776053773) (.fork (leaf 95115071037483) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (leaf 95110776004621))))) (.fork (.fork (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071037453))) (.fork (leaf 742796666782183246296282071052) (.fork (leaf 4292909) (leaf 4309293)))) (.fork (.fork (leaf 4358445) (.fork (leaf 34637770711055) (leaf 747768376060085867642511212558))) (.fork (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534)) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))))) (.fork (.fork (.fork (.fork (leaf 747768374289135386171611070478) (.fork (leaf 4358447) (leaf 26941189365801))) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416605737)))) (.fork (.fork (leaf 26941055115281) (.fork (leaf 35737416605713) (leaf 32439284441139))) (.fork (.fork (leaf 63225610018867) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (leaf 4227381) (.fork (leaf 4358453) (leaf 65425170161715))) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 34638307581975)))) (.fork (.fork (leaf 65425170161703) (.fork (leaf 65424633159703) (leaf 767577834835439091427274178582))) (.fork (.fork (leaf 767577834835412069279418597398) (leaf 35738356228151)) (.fork (leaf 35737953558581) (leaf 31339772813353))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 31339772715033)))) (.fork (.fork (leaf 66524279136281) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119897) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (leaf 34638576050203) (.fork (leaf 67624193450011) (leaf 35738222026797)))) (.fork (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (leaf 68723570810925)))))) (.fork (.fork (.fork (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 34638576148527)))) (.fork (.fork (leaf 34638307647519) (.fork (leaf 35738356260897) (leaf 70922862583869))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (leaf 4292929) (.fork (leaf 4358465) (leaf 4399639)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 802244386511814691661852196868) (leaf 4342085))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4391237) (.fork (leaf 52232641437767) (leaf 50033081294923))) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4292939)))) (.fork (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188))) (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 53332555735117) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4342093) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (leaf 53332689952847) (.fork (leaf 53331750412365) (leaf 44535523155985)))) (.fork (.fork (leaf 53331750412305) (.fork (leaf 53331750395921) (leaf 831958574674898568059919368264))) (.fork (.fork (leaf 4292945) (leaf 4342097)) (.fork (leaf 50033618231379) (leaf 836910939368709852820780105746)))))) (.fork (.fork (.fork (.fork (leaf 48934106603603) (.fork (leaf 4325715) (leaf 64327672045589))) (.fork (leaf 841863304062557166928214507540) (.fork (leaf 841863304062557166928214507588) (leaf 846815668756404478286534066198)))) (.fork (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 846815668756404478836625522710))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 53332287348761) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865689))) (.fork (leaf 66526963769369) (.fork (leaf 67626206978075) (leaf 52232909905947)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725718605901) (leaf 53332555767885))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 70926889394269) (leaf 53332690034767))) (.fork (.fork (leaf 53332690001999) (leaf 53332689936415)) (.fork (leaf 52232641437727) (leaf 871577492225609515379708264480))))) (.fork (.fork (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (leaf 4227425) (.fork (leaf 4366867) (leaf 4391265)))) (.fork (.fork (leaf 124801751228515) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))) (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4358499) (leaf 4391267)))))) (.fork (.fork (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731273482279) (leaf 65428391780451))) (.fork (leaf 66527500754985) (.fork (leaf 66527500738601) (leaf 891386950410734484999266664520)))) (.fork (.fork (leaf 4227433) (.fork (leaf 4309353) (leaf 4358505))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (leaf 58830516477995))))) (.fork (.fork (.fork (leaf 68726792478765) (.fork (leaf 68726792233005) (leaf 906244044492249402425136169038))) (.fork (leaf 4260207) (.fork (leaf 4334095) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 63228563054643) (leaf 68727597867123))) (.fork (.fork (leaf 68727329415221) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 66528440148023))) (.fork (leaf 65428660084791) (.fork (leaf 70926621024345) (leaf 931005867666333557036501631032)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4301323) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (leaf 68727732002875))))) (.fork (.fork (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4235779)))) (.fork (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889394241))) (.fork (.fork (leaf 70926620958785) (leaf 950815326183454880137596502112)) (.fork (leaf 4391297) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4571523) (.fork (leaf 960700713901814876047806603268) (leaf 4571525))) (.fork (.fork (leaf 78624276406403) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109412615250051))))) (.fork (.fork (.fork (leaf 965653078595662189055595044870) (.fork (leaf 110510650499207) (leaf 110510650499205))) (.fork (leaf 114912455172233) (.fork (leaf 85221614641283) (leaf 85221748859011)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))) (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 96216999387271) (leaf 113809185431687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4571535)))) (.fork (.fork (leaf 88520417992841) (.fork (leaf 79724190703633) (leaf 88520417992721))) (.fork (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))))) (.fork (.fork (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))) (.fork (leaf 123709085196433) (.fork (leaf 4424081) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 117110136283269))) (.fork (.fork (leaf 134704470073493) (leaf 1005262323854377006304043515926)) (.fork (leaf 4522391) (leaf 120407194820635)))))) (.fork (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 88521357615247) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 106113677910161) (leaf 106113677893777))) (.fork (.fork (leaf 123705863938193) (leaf 123708011454609)) (.fork (leaf 141302345244833) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 99517413499013))) (.fork (leaf 1044890913106860332580175134758) (.fork (leaf 4456871) (leaf 97318390292525)))) (.fork (.fork (leaf 130303739125805) (.fork (leaf 103915728511021) (leaf 97318390046765))) (.fork (.fork (leaf 130304007577645) (leaf 130303739076653)) (.fork (leaf 130304812884013) (leaf 130303738880045)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (.fork (leaf 4489645) (leaf 131403384971407))) (.fork (leaf 131404458745999) (.fork (leaf 131404458745903) (leaf 131403384741935)))) (.fork (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078))) (.fork (leaf 1064685864255900868649226977326) (.fork (leaf 4489647) (leaf 97318524526737))))) (.fork (.fork (.fork (leaf 132503030849709) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (leaf 132503030833297) (.fork (leaf 101716973625397) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 136905640845493) (.fork (leaf 136902151184565) (leaf 141303955857593))) (.fork (.fork (leaf 106115557138605) (leaf 139101174472877)) (.fork (leaf 139100905971885) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 141300197744825) (.fork (leaf 141300197744801) (leaf 1109271653573446052925511303232))) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)))) (.fork (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))) (.fork (leaf 1119166712108040132263515553860) (.fork (leaf 119311307448517) (leaf 121510330736837)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (.fork (leaf 118210990497927) (leaf 1124119076801887445271303995462)) (.fork (leaf 119311441666247) (leaf 4587975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110514274869385) (.fork (leaf 119310502109321) (leaf 128106595131529))) (.fork (leaf 1129071441495734758279226654792) (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4587977) (leaf 1134023806189564056888371396682))))) (.fork (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4538827))) (.fork (leaf 4587979) (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883411369896696709196)))) (.fork (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 131405666967751) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559)))))) (.fork (.fork (.fork (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131405532717199))) (.fork (leaf 131406606491847) (.fork (leaf 131405532684431) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143923699357457876775989264462))) (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 132505178595533) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 123709085573321) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (leaf 132506252353743) (.fork (leaf 132505178595473) (leaf 123709085556937)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 114912724066449) (leaf 132506252353741))) (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506252353681) (.fork (leaf 120410953392339) (leaf 133605092925651))) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 123709890961621) (.fork (leaf 135804653068487) (leaf 135804653068375))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 119311441764553)) (.fork (leaf 136903762043093) (leaf 123709622509769))))) (.fork (.fork (.fork (leaf 136903762043081) (.fork (leaf 123709622493385) (leaf 136903762026697))) (.fork (leaf 136904298930377) (.fork (leaf 122610379350171) (leaf 121510733373595)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 138003407790235) (leaf 123709890977997))) (.fork (.fork (leaf 121510733455565) (leaf 123709890928845)) (.fork (leaf 139103322218701) (leaf 123709890863261)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (.fork (leaf 1178595087880760525202285363292) (leaf 4489693))) (.fork (leaf 123710025162959) (.fork (leaf 1183547452574598831010953281630) (leaf 4456927)))) (.fork (.fork (leaf 4587999) (.fork (leaf 141302345474265) (leaf 1188499817268446144018875940960))) (.fork (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504)) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))))) (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4489697))) (.fork (leaf 4522465) (.fork (leaf 4563499) (leaf 4588001)))) (.fork (.fork (leaf 129207986053219) (.fork (leaf 127008828317795) (leaf 127008828055651))) (.fork (.fork (leaf 133605898084451) (leaf 133605897822307)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4588003) (.fork (leaf 128108608643271) (leaf 135805726941411)))) (.fork (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 132506789388489))) (.fork (.fork (leaf 136905372803273) (leaf 141303956250857)) (.fork (leaf 131407411962059) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 132507057873069) (.fork (leaf 130307900154029) (leaf 132507057823917))) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 132507192090831) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)))))) (.fork (.fork (.fork (.fork (leaf 4456943) (.fork (leaf 4588015) (leaf 1228113899115946189564484649072))) (.fork (leaf 1228113899115955196763739390064) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216)))) (.fork (.fork (leaf 1228113899115955198964373258352) (.fork (leaf 1228113899115955198964373520496) (leaf 4424177))) (.fork (.fork (leaf 4489713) (leaf 4530727)) (.fork (leaf 4555249) (leaf 4588017))))) (.fork (.fork (.fork (leaf 134706483716307) (.fork (leaf 135805995344051) (leaf 136905641320661))) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (.fork (leaf 1238016210762704572061983342708) (leaf 4522485)) (.fork (leaf 136905775538391) (leaf 1247920940039696207939779362936))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705215139034103928) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221737177612408))) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4497955) (leaf 4588025)))) (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 138005018534011))))) (.fork (.fork (.fork (leaf 138005018271867) (.fork (leaf 1257824460501553204927940493436) (leaf 4465183))) (.fork (leaf 4432411) (.fork (leaf 141304224751857) (leaf 141304224751841)))) (.fork (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141303956250849))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015)))) (.fork (.fork (leaf 1286173) (.fork (leaf 1318945) (leaf 1368103))) (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (leaf 1531963))))) (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))) (.fork (leaf 1630279) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (leaf 1695823) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (leaf 1843297))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1908841) (.fork (leaf 1957999) (leaf 2007157))) (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (leaf 2105473) (.fork (leaf 96216998600721) (leaf 137998441078801))) (.fork (.fork (leaf 99517546799151) (leaf 138003004481621)) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16912572540))) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 131951059927056)))) (.fork (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 17046855806))) (.fork (.fork (leaf 139648178307096) (leaf 11677319203)) (.fork (leaf 11678277678) (leaf 12080021539)))))) (.fork (.fork (.fork (.fork (leaf 12886237248) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (leaf 16643981347) (.fork (leaf 17046683683) (leaf 17046986878)))) (.fork (.fork (leaf 105564793733166) (.fork (leaf 116559910174766) (leaf 131953073193006))) (.fork (.fork (leaf 139649654702126) (leaf 139650057355316)) (.fork (leaf 116561118134336) (leaf 123158187999296))))) (.fork (.fork (.fork (leaf 131954281152576) (.fork (leaf 139650862661696) (leaf 16107724912))) (.fork (leaf 16913031292) (.fork (leaf 17046683715) (leaf 17047249022)))) (.fork (.fork (leaf 139651399532616) (.fork (leaf 139651667968076) (leaf 131955220676686))) (.fork (.fork (leaf 138552290541646) (leaf 139651802185806)) (.fork (leaf 131955623329876) (leaf 139652204838996)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955757547606) (.fork (leaf 139652339056726) (leaf 139653010145376))) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654620758136)))) (.fork (.fork (leaf 139654889193596) (.fork (leaf 2236427) (leaf 2465803))) (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2629643) (leaf 2727947))))) (.fork (.fork (.fork (leaf 2891787) (.fork (leaf 3088395) (leaf 3121163))) (.fork (leaf 3285131) (.fork (leaf 3530891) (leaf 3743883)))) (.fork (.fork (leaf 3940491) (.fork (leaf 30669930512) (leaf 32280543248))) (.fork (.fork (leaf 33354285072) (leaf 2433059)) (.fork (leaf 2465827) (leaf 2482211)))))) (.fork (.fork (.fork (.fork (leaf 2531363) (.fork (leaf 2629667) (leaf 2727971))) (.fork (leaf 2891811) (.fork (leaf 3088419) (leaf 3088547)))) (.fork (.fork (leaf 3121187) (.fork (leaf 3514531) (leaf 3530915))) (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 4071587) (leaf 18859016238))))) (.fork (.fork (.fork (leaf 20738064430) (.fork (leaf 25569902638) (leaf 32280789038))) (.fork (leaf 18859163712) (.fork (leaf 20738211904) (leaf 25570050112)))) (.fork (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699))) (.fork (.fork (leaf 2891843) (leaf 3088451)) (.fork (leaf 3088579) (leaf 3530947))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3940547))) (.fork (leaf 28925558856) (.fork (leaf 21543632974) (leaf 21543682132)))) (.fork (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 20335951984))) (.fork (.fork (leaf 20738605168) (leaf 20872822896)) (.fork (leaf 21543911536) (leaf 23020306544))))) (.fork (.fork (.fork (leaf 23691395184) (.fork (leaf 25302007920) (leaf 25570443376))) (.fork (leaf 26912620656) (.fork (leaf 30670717040) (leaf 31476023408)))) (.fork (.fork (leaf 32281329776) (.fork (leaf 18322784380) (leaf 21544009852))) (.fork (.fork (leaf 33355169916) (leaf 18322800766)) (.fork (leaf 18859671678) (leaf 19933413502)))))) (.fork (.fork (.fork (.fork (leaf 20201848958) (.fork (leaf 20336066686) (leaf 20738719870))) (.fork (leaf 20872937598) (.fork (leaf 21544026238) (leaf 22349332606)))) (.fork (.fork (leaf 22483550334) (.fork (leaf 22886203518) (leaf 23020421246))) (.fork (.fork (leaf 23691509886) (leaf 25302122622)) (.fork (leaf 25570558078) (leaf 26241646718))))) (.fork (.fork (.fork (leaf 26912735358) (.fork (leaf 28926001278) (leaf 29328654462))) (.fork (leaf 30133960830) (.fork (leaf 30670831742) (leaf 30939267198)))) (.fork (.fork (leaf 31073484926) (.fork (leaf 31476138110) (leaf 31610355838))) (.fork (.fork (leaf 32281444478) (leaf 33355186302)) (.fork (leaf 33892057214) (leaf 34160492670)))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [307103758846492568336764928,307104351286022947008974849,43893531317140859200334999466348547,186104251986542214890497141950568992772,204715715923834479875035254791665913865,180786690887054981592196098807461842954,2795589178279578608743152335584827031729545696354209435662,42512821916204311943080085215842319,32886730854116157514563312765433374896712696565785,1644360053834124851059899494347431228936221,22068687851214777970012097658523684,43567269502090665129625028923592742,31235564463070449511865100141695015,4753999269073820604872522731562,180786691055414826934773596026428461099,180786691055414826935007800800579948589,180786691055417244786286724495748370479,3169205089899514502266808700976,42918648374063510722972253082226752,3288099321908733349556975439938,3268289863133344097525284802627,329668097554835392535778668967513034822,3169281252668872079474821173321,206045106109543777467506054760994902090,25962752021863400093065534578921549,25962752094399687139706233443356750,1644360053834124851057981014944967000494162,186104252075675106644611919399380095060,265862232723678548598829126245079847000,25962722379003041012121119165550686,3169205088866370713557492830303,186104252075671479867369263687937560674,43162096766047774152942870219264099,43242750948432238402841872903016549,1676988604278473241580881439276315462733926,30830530399284353119650688324735079,252567355894381476621443718037472710761,25962722349988821341376621411569779,32454242362093741088905258800255099,760349891013496714025773096096321950924712764856275071,25962682735907564155164629111148673,760341120219373510069379499691123885335545539798700165,38944762046103104066176506045403273,337644439194159096572332202881644892299,311059879228909325849004238567654428812,25962752089563983807211123655053454,3961659608259324773984574607505,329669314529129430118844100839923421337,2177964678688214697677821434996383518560410,370210605675735188022168430346980233371,329669314529127012267078770800868200604,44542568424457712653901311507501214,41945152189828673927506035142103201,32941148910537959254101271706013860,3424329589804749168920475707445030308054542324329608958339328795054245,4555904682500627811459051950248,30830976061325863755319075577106603,30830976061325863755319076650913966,329668097554835392831448998308226797745,1137509385371621685994188157317080332076561649256304819,364893693692595524530553202105858855094,265862475864968302991017218532130721981,24502874146735860711267074377715902,1644360053834124834132871930343378427252930,3486193907448872446047302979779,1481004570367263352856031381048371540398279,42837340469862738669863241236418773,5268800961895575607762986799320,43486615319706200879726026239840473,45434994447018386152554990564085985,41944676733798531495709248820711650,145238626531,359576781709455861038937973864737476836,362235237701025692784745587985298165989,140938350822,42593713841115384949275560861864167,142014189800,42918232394773811676058716882440425,5239090400952726481165407817962,143085310187,143087145196,143085048045,143086751983,143087014128,144159052018,147386044659,148457951476,367552149684165356276360816226419544309,149531693302,150605435127,150605369593,372869061667305019767976044467540922618,43243404621879115461828206064210171,42837994143311386508185462827782396,43162037289307330768059620097659133,42513000181990477314493308056506622,8762595218031459531729805416698111,8762595218031459531729811590746368,168822178868777292876783065939612930305,45515668438861625791706024665813250,168828020777256139983637985154167935235,44461379309302662587322272380752132,25963197756440607443559670334099718,26936753373896771997326899487871239,37159692081219635016118158491750664,2931508511770125558515583160585,2931520601028285667213412929802,4555910727129671834804542804235,32291636424574613711617968346075404,3169281252668872081673844429069,4437086614293784211702045217038,4437010451524426632295009489167,30830500683885788332523516058833168,3486193907448908483642562449681,3723878398533908756916214698258,3763492480381300689683561189651,3486156430305742534773857849620,3486193907448908474844321943829,4753961791930654664802058637591,4753999269073784576075503767832,3327718239459457803828834079001,3307908780684068547398021353754,2733473164185317259833700913435,4991683760158784831759117455644,4991683760158820860556136419613,2931509719957967308410813944094,3347527697054273456135469601055,4991675297235325671585865273633,4991683760158820886948710453538,4991683760158820886948711502115,4575694797429831507103957061924,3565412400770423373424914338086,3288099321908733349558586052903,3288099321908679299764377227560,4555904681762703998716461060394,4555904683533645479585176228139,4753999269073820613670764810540,4753999269073820613670763237677,4575714142308998702820921643310,4575714142308998702819847901487,4753999269073820613668615754032,3803107770711970567280909095217,4892646137688395506226247962930,4952064843050818288247933374771,4714380351523042100809141457204,4734189810298395324043813130549,4437086614293820249295157203255,3169281252668908119269104423224,3307908780684086572791647113529,4555904683533645479586786840890,4476666848432160529054062219581,24014927634359034497631122274652479,3169272794910591342927906902336,25962722379003041012127721604518209,4555904684271605314527447880002,26936278003712760627722096963096899,30507200268063640538086415674380612,760336735714396183146176058533612754111600567121285445,175400714450346771851381695739424308123924785664326,354244615838900883189965544579389296970,5620457541502900817219817707998975871757128013,353584789282056866021444330250694627664,1481023850745019859579198114395175669469524,30830976061325863755319075576910166,265862395022569459069324686621476655448,28558900489820572638091760171454809,303082807244587407241764982834264805723,36997413005813602061590891610771805,30830530399283615249872336041447775,37321812696675042628810070742700385,96427563187681249660379117067344543429179911622976408907059558,372203474579307724337596985681841820008,3288214172222996153545508917609,305741587804218826545941785975734964587,38944762012251852933385782236811628,2874788520043643710325391624171279861748078,25962752094399687247816819930993007,25962752094407951443202838046871920,3961659608259324773984574411121,2989209139297966947522438753201266093920626,760345506196178255317212481390793485834942721522864502,3054543353746787132507406677828165590520184,3424329589804553009491244873540470740817804855769896495523575317336443,25962752094399687139712835882324349,92815524264696251105940103136656757633790423011711,4728248030571272513877362856824835262816522625,26286993318060046824709804441833858,204715715834672574343773432228915319171,204715715923870747649659740058528387460,43486476661956663344217073532375429,41216391921715633288841700593537415,37322139533397595678552304642298250,37159860451945310204367207345000844,3005542694857550762757587873009091034943886,92815613478567410360157761855444102863691320332688,25962752021863400093087530986475924,32453905642403350847595833979310485,24014927625896553688260121381278102,265862475855098635551324661907001446807,265862476172013705378482625205320028568,751327671079381300143742187551609514912241527158018460,4753999269073712500858944393630,180786690887019922300633359198328099232,24014927634359181999515117696553378,303082807254493345407579024947864146339,37321971167507623768772758745551268,2373973971095984761285114265297955621310885,38944762046103104048166506657517991,212690516020829156466243086382749716904,303082807244587407241764982818158678442,6228786307182565075845311304769719412675682133601303859628,4555925234239507208155616022958,36997412993724048717548217946083760,30506011840789484884347094132560305,41216391921714895220887385137385907,40242836246231619401088478442164663,36348613611995263976402144514281913,22068687851214777970012093631697338,329669314529122175530854708355058373052,329669314529127008725411999445253886398,329669314647975300667699457731209990591,329669071219445975590522201567422583232,11330096293040006539402480719477573655202959809,38944762012252443247225932884709826,88431287059663199562113333663126607758584455467459,19148842992262549350840910433325509,11683460271360928952060639893885384,52093929536524157817292,138253991962742876746046859520825102798,760346967697946270602603762683033794519740114804871631,2337505251030925999026462626258,24014917722375353907459193165091284,269408099157023010857464874322448136472502234062623192,285803329829580036330057194135986016730,303083537579696609788990885333387448795,329669314647975300667573350337057657308,186104251986539796595883853344057594334,200727545634048443732645679314963468768,2700651024622628291532537856485110651982305,303083537579696611560004540344373088738,329668097554835392536229035534836044260,30506011845625926573000522282570214,30506011845625926572996116450415080,3169205089899388377286107468266,24014917728420868575359661779751403,186112527843532962585957180180877545965,904041075565377901303083763644125965554756691874288112,186112527843532957715494280982608220657,307089591692989750500954610,372203474579310141894088338353777873396,1377018814961397307350238384927253429764400767595287030,4437078158896686718790319641081,30830530399283615249872344632398330,1484762177390065355692633735131492906238236153158734334,2700651024622568841397317967286723029668351]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1488747453264598883740747886993541720855698656572870704986499735554164750375229399571116070861186850292252251176119804448689664394707672639380368070543300256124659643996116723311687073369952584545011708524288485004768749115398729180510431148584495105944279259687644193744135559589543330658739091970441754032062812223377981425285906662759219953106692170861751320958168621359977158476242344612210498697545949370995033539064477027702372565081640440627459754810873722582785368922147431456908195321919062318517226297430352235002011451013745039916603742454275011023279469831534857290784484408691807837779334813989315596708468425879504151489207019923447344911677227253434636103068381535240045492960350985300856561797092443122839479721654326985424301527889318500837290038315326462095279246280782788262579672393329030195902667522094082787964486804682990620195102405012693142284608533130659582902061389693265485708612644743702961571495208808944377058245126495811940435531014235062361404236953261713453165004639593166933165291589240710394406191167947290047746827264590081069007097323470936791469261397412894569105441179845495271514974294915912599850061462466111553281479170667113898119797818666144390941386908612533286154559856760591727995333648742685618673663744404355771689290061760262728206937515509530638637254252227075343926905983133192792771071237233358820098388181873305446945773150422373054587260978494982907220923565115386991336819446720496872241269270879973142671881447554743151109718161231078828283944506552200237423421741097195344722766361698741183064474639012943279512658882544705949694452145181008355260883048847662936614633671673690101465740120012879073698789729893596660752643189978728934602736084688243140506092321911907638745177317146248532171139710380085365328776260837671413610619916272910822276877916913444036897888065749655453414438001806504434003293780578932140504170358342563086031931802367819589793436224895692411261658682209625883596962418941863935887574694516200770445962472057076348887810817343141111148057396282766639503788687442094679483840947437896614143403206825967851240283194369366616031886642571087976688008740604564902522492138406921869628173425305939869628167699580478808427697952076771069118727940548738145678086871913922339788061572667215532234601151645544638351546749368475433848858255690419332245448991766868466424018099349219683606569571549324273024305044917174305027215583309133248672795612387554159328887156998231012107517364839715441381375544474945737838191419971805609585003110049715417840644560566734367081273598441643146159607056152110682423740107701805811629026848960264506507468929662364544665742075680450271939267516957573922809884615872298320935811540893036667920574608746989846613014429772034010646463144396185820877817764451962450593664593877977258277349579476253323747478302166181827542855812132001539181055664117756973464224275048322069458195047457747171768972211624137134934067457718887957068753338740655381046003482127547747639768981045709039376099912618891871820244428794139298776189818587339608666887480826354214726963609156904819961986409710757010976319372827572669243427394561844569341259956744532105034099590401202774610099300170876566710403077631583829188883953953262440636063694386293209329284836944357249901182664824873716693844060147231787887266870838403353124251982832717352524350864373524402348481177531051194423866240548040694146244580420090266725714094652691139894173880784954696513337561436335374599051225667289330558354343312187293135675080110009887373951661952453300642939504858756050065469422583771737979732240928171107302026604229668965926244417847758716194143801845797294484894275822392170810921554732811966843908618704209249412294297664937712554520932288274377287766795119741282744596456025730471073707773239453702349761284002715854350015921592017042187202888839601076667619141104716124128819280508473006921823329794687170715490627370077423052240968684786964564026570528738067851697260506748646502033081529614298845870067301306650359335940521862589059330598596438464282922266463349727748946422114025958680109269954946783414475453077279790666824241450688962571516992827942533099773516830953454172991883244736030)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [24014917718748576448615305640972808,329668746621658105445370254809787535882,24014927625896258540359344638300684,24015016763624011405781651561878031,252563705030939839788697532302248219152,25962752089563983933305310782460433,24014897915335315691232747059417628,200727545099191854217987136265122157086,24014917721167018437698118224187935,181245382982185712283525437601411127642498677510688,30506011840789780536655427723366953,1524633828094222000490236751289607484871213,180781498580257865239828013289903985198,25962128092829455029901055595909681,12489800319747866538855322418346349022702473778,2693930422095688636439908979256,4268724344014864689867306308157,24014917728420573355390289171452480,28558900489820572638091759902822978,4991675296496897394107794231880,22068687851210498055109441380160073,2700651025271695116663889076865795320353354,40242836246231619959596413208760909,329669071140206928168818579449109287502,3486190280671449630956797825616,92814542933886252825460944645216400648388741108305,38944762031595994230822947792097876,30506011840789780536695022758957653,24014927624687332720740317417149015,3169277634155644630609611985498,227315350190566762419493051415436923484,27748455833809861944499745350947423,3169243775968373949579543351907,329669314529127012267511116365095768677,329669071140206931710737561194981757545,40242806545342525758679089252143724,3169277630613869768457377845871,181244044981035924937849545678570439377933604229750,265862475835275876673440246468148990584,354244615838900884223001227105633669753,4753999269073820598275452965506,3486193907448872446047034544772,25962128094038233131441306458690183,180786691055414826935007816193742738056,26936109651121710621469832621757068,1524633828094222000490236733244422649811597,200732819238884918937041060379077350033,4536115777825355249546074100371,1426203646406363384273394832021,3169277634155644652601455579805,3169281252668745956693143196318,2931508511770089520916028691103,186112527843532957715494280982608614048,186112527843532957715494280982071349921,186112527843532957715494258991838794402,3723874771756449871246443418276,5229169955971864506967905407654,5556111869978225804651614343847,92815791955315706860669404624393701683093110198954,2931508511032147689380639904427,40242766921589124632237455900676780,1524633828094222000489941603380030085534381,1524633828094222000490384325211408151646894,92815613549351460159653088423135823519259230671536,22068687872975737888951016173572786,760349891013496713360023352633017666443799748428108468,112692759038186976157081186305158818958779754252025966721766072,55635704398676391727803,27422946905149825990960749471699644,26773830569670458164952863059579581,8762595218031459423623622881809086,8762981469831269181649889574097599,43162017529416284924488251405865664,42918628614172464879400884390433473,4728297049178066305686955455784187424462181058,4753999269073820613670762746565,37159692092102476203906832300872390,28558593473437274946095822220038856,43242939167307185580800907216589514,36348613582981044467807019990553291,43242770778445114142980012639425231,25962752021863399894898354881598160,25962752089563983933311912147686098,307098004867506436405859027,307098595055344753263907540,307092691088311704374088405,307102727270154442511880918,307099775971259828217975512,307104498445846681106125529,307100366303098983942591194,307102727774482833986687707,307104498661913910103642844,307102727270018103070036701,307102727270141248372347614,307100366086899813549740767,307098004759420045348967136,4714380351523042100796253967075,307102137334557287205180133,307102137442643678262072038,36672854840491326939714692990800615,307100956238586188086514408,2700649695394632506612532377560599725740777,17841979199965359313391569678112362259917837036,2177975979803427210865569337747048438960877,22123722304672829494210973290482568151075001072,2765985240126282343222758769305511493243640,2482868979834837340332711934087987131060985,3005542694857550739783865175578043629310714,2177975977045039327527820152583231652762363,2700651025677343308732789910227289700176636,22123722304672829494203719735564880376026764030,168831104307700759727837183830066074367,92815524346369336078631532366491218702825454736130,20874880581530969192375888160014744362070446851,17841979203953043300746317296931891835472057095,36997413005813602061590875504644872,22123722304672342468755000945334332343126987529,99393441429340613948591674829854779637900794663691,3288119873500074831258585699085,329669071140206931710737556789419053838,26936278024267008336379222115619599,36997412991305459100454209546621713,3169272794910591327533938545427,2700641055169211539279876315016958179709716,30830530399284353119635293014463253,329668097535028352202810854116779627287,22123733202348796325751747114245890524152468248,36997412993723310739679069849522970,329669071140206931710863664183571387163,25962752021863252519119547878773533,32454083870705731396463146419360546,1644360053834124854685791491456983064056613,17841979199965359313391569678220470654631023399,12489800319747866538846859789963036431543964458,2700649696043699287016580255654956723737389,329668746621656897552262067939249230643,34753566459996380427636555832741417969961038425321494710162237,186112527932696078223738353070452773694,6228819238102832830536411898198665575206750208203872375616,168829806045311986642802978378218902340,20609265654098647177176492921983814,20609265654098647285262883978875719,20609265660144014235084579724989256,20609315163236851997049376003724105,20609265645636166547960479755932490,1383064405920707831359791469045854163571531,20609434005480475819603176643236685,168832483491746767561028375376466154318,1370957967671386056936131691269840238911890657045254991,1370957967805201417163056900149885376535218642663904080,168831509886574236076400662001811329873,168831104238376118413894083522633012050,175391526543324977234647383016854842881073394094931,168831104238376111624879770450149118805,168830211743020449517901954486183039831,168829806045311983838897879174367056729,24989711411647997950219589423764318,2015865205591943638106827291766257961483545649517189783546444962555668339464704872,38944762012252443229196140943807339,1383058424394796122671637311369066266923885,170161792686515289028049539732460671855,18824324472458768444223765541557107,186112527843532962585993213375943021429,7293415974568579436936162572150755397949360049355028105118565036102527,44715231907040337171332,1436808116996716155927594369992978168182640068677473159,20609027921241969256234967634842504,319035490691580148381606974190956974986,96427464503351810915525711137601238602163823171663254672282515,904041075565377921906117698301859367216473538402980756,20608839745893516907075554282705815,1383067063889436213576015504203278878774168,186112527843532957272772423213578982300,45600675622578395648930,1383057094192898005207434021762363069698980,883692196341553593030756270735948007710040201649950307646481470377,36348544258338844324355649970377642,37970849813664483375029323817423788,38133366582022163029149297513436077,329669071140211768447159828212205753262,6228819237371858890066818179663399565635716939528687326136,107677697782156332955455546982673157297491663838976164132885436,168828669596456981829368571593855603646,47488005385650867809735789113038064164942975392529023827896601538487129025,117294695086869232311560892440361669062061644157896,1383066401060845061311529570453636579201993,25962128094038233149460105430832074,421300192867131270303997275433830629278242933914880727656372278219,175391526543324977153517745811174196972695677440973,3016268536164266604342102009509224348615480805237666943951,1685199085051895914015898220603048354278323534860921597487499572253651,285800165773683075890510620397005116373,11330014615965239826388342536995014070739833815,2613537410436457623045997459074171646907352,374189365104777905589210038617256006048644514963362777,904041075565377921905630841241999991822377204750488538,310731423766882330552964059,3424301612812163535502388789992385254108296807989143373812987697959901,168829156215831155805727902145819055071,789893213314714669683332142723979490403703909256082451873498829800,1132574708316795968929658889488231364563946,20609156658543574180631690551628779,133675315476334094186593609983769509175856521064164799502232101718751963721570739965033917072552339336850963308020700470226189582061336733413310564190965291302781769104124240183054513383511039]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 18921343171369565908496210313182017053171993571988409539834900056778906845261534004663376239931811048121223813107748430978780441654315631012288320704627952546257262337553595844932012454027248209095105269302079370111110255823596058969972777976566132607346207048520016936426641070095175748121806708504100875994179576047611676684913023495617734819010323789679744392795817289123643564229035363917560951365677063676298603363623876598431313105472532988551703282434967130625771011628473261256779071898132577978632952490516304862813285702440870488888064852079281954204659228743699890917344199207611367463441631759888902128931208381978061943787621914999960885678020369354253885100964694964483659805029225829405141435706383914679522648749623346004981703781687564730344715976145517209282743722864565786774618177734891137054502225628294184386979344304273425175133854082003639348827384724349316112499219745294894654454067450323907636211628380765852007941641160326534722835929529608247891358224233440958243076029034120296979256810714373165437593598054655924968387050180986142042257384628297349638977782702841927218795099816842716059088661494570667081870476822611401815924337658770674466102283419821778377855039616936022030231588987506653090453635680066468600813141716563201779682518466759759065539939738993187705736746979012371198348973888901739819550947279586079484600696790952937234442129041598364109566371739342798813339608740041337042634142102844349688963460780340340918640967062642597994513446215563677510318568671573820952410956224504138043977954202742473611798897291025040957706879048271773779658395388266153996452789970849046753839564498804178890290128580972164588186739933947529783182384776810980444214486168423989545012551130243480717886560102454337782407251796462271928413718570442982395842819210810882586778584105900846575974017387307641436762865768304524705527131864951773003830727071386267750741405332653935023952781677436579378016640363298960716124257982991861209177460675754910567085597866733319984085189838928167328538883755598816518221785070476244210802206195298971493993703595549351971908272843618470121695947737257007332138123552721448169393032108286752731672473761786355895010155855795068312404100545664271928525436552526075583317368186969431914207596897195107188655046266035145799026908721336277233667861337261080593611462609063142257871160066475000433691359249865030350225104779650261937142696198511159714144371860453321902760089122870088720907684234021860966131898368866437776629502302170691973565162078827547003279484414738630458818599986983590272969582549285888763088172935738384148105211160281915445680726959147885557671321325930525867445227985786179311360713418925589375364122234775410699262723455447179339527871273632706972051699539505942804256858264740839049625122667834504581371953935064583400514839777711790612993556748211028858930975319880844791834698645875327168479864019541909280398619890087922474556365955220845120252089243195774595374190003370073239160742287568713601279780035006899107211188056449123322926149981206988518090361581680022917777266391485300289617393631256421750812378223673583498294661662684748664539826717440495027675242689350329665279345940059414115924422844383236345648696913897743068925798395378504973861824149568339560390637131772504559209741887961477536390384965086447057115018939776912539801719514419032257788609569924518243572648179622293963265463703379589525340895090844266486340329360280420491445260572917363362488231191234730330435900010112156823969783846723764028644175279274059208154356549310573216187170842146036631395912353447586074730696538810528796825440611510373653300620790399458830552192853443618950267202944175988658865899632673626178867256342039462423515195994490880032533285610282332746727810030513137596843949920235669146411492804834834570165047934438891714400443131165823497598467838359581207924940992300418513358105632819824203551417107044078049803851631952308666366965168604082832552255925581124591787625408345808061562)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [310731423478434250561688700,1524633828094221989609609226821979234014368,700482399175885653210298252422379993181732085902185641,290168320413929205233292468,229799997256355649845776555332977101713962132796385259771912609385514262434999,11230887671163771570968805508700633481554896989901770069251,760347698359556507416809256171041854110839768793617733,168830779769297740889907948998577493377,205712778838913311648423129355998101982504283548446366685403911558,467949933300265195110252917098700480640665974192277058238438882512673790384759064869103343597264038105937752686171538,5392407333373128402999668197556296151407946487435883495159786832926102,8478221253777267383975332458928391737007109028050008583671359428021309779606561742915191038907867,8807608129509460633406829048960232760158028673801503092755487422098746751022511129903316779465513218957481462,131243521708234492729697030159453005045121598130908441741757982746184571848696676586659880875841394167,153389435198883766224984118406294438899191962375749925624013301149031597697159019938048935235462206968,816266682942792967485874169132972652326947440388299878282201404927]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4710056602199433064668873171972242364313606308914423199258130176358419911676367614486479022263152677932813049282158309498514211347795022307736328511069720551703350130820999890555288874604540956412338004608113014829811297868201767452737163630899557056394389674838194521479234949143494503193560814029955356159920546746280158501663476228307892204124730902162822464516281009706832659683753506569913284858710101835931155369066706835450604724417691980324098918145130681975557528313442236471011012940795653471658079156351813618373606697168307790924765811546581881709849702666283324478111235010393412540073648134324049481335033764205071102271632426012130825221837960855603527833436840532982882653132367819627401459736425922790207351039512394256839240676960752475360059457314440508332930603635440941071788638420915412819671785788013878150584617710296540635959740155143522138097237846141757122048647926119765352766350016850797778088754874290937729982794682168468082984148480023967189917339516171205354075232895193651910753148226413243134440282663930373069090131125281294028202671918251803208643422994981195941027702662040402009609570422209844627137518077329826506540867807076150936024675047048882378968710590408080892932899022478616365423291079745294449082489856479547296036100683212971816573974449068314587051255675842547589960793549649948577868497248226686515706780800869075220034234059790564692478191973333518380749350432510301505286657390118475052969536424075986718682771696343557451180446551570793270282158629133044886975826671196197883895875649063326105327727207140172530765335293598256926011637359117041363780551401023081584304452706989366341684859000924768702629256771309766899963921735180889928381797955800163533894981088215551569387177083265098811988629901729563188668760162708264132353993836209310846615619636015197334502688301128974863718422686251143548659622225066014460544924924703564429626948348490808456009191217644896902989823463703329087429594172600890771431752161471198631654231444461598526725324990528712119916091271064364442957612313431459230522689512604188773226525509333767643782073029843914537343853263765493625515691261874488856091944667737681783904121849067724209474971972047573918550154674649718583155144489227137771170142255650284232006351478283564958354160568316718096028349281112589101372281566987584377707911937805443429044123886553776578111421564464287516947317347349051751170027651438617585898689306353118429791198971892862605481809856042091712168683465355357248747869010449832523198694219419416436040302830435250885566543200815536345488201113675337402547729993422666073828281627194857619066188765442494135484239650012533064908562119404152715959934092093352527667168213289455620737026450505178665179413417230825007478758339784477522716899113566634679987930949975712583084740741338281685250319389602975506184438469829712205307611479309508388829185009251777686710048003914054601998762014271232394479141741)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [126335341539640238089807814295934497288350422914259973343407535353012402503702254977128002,92003431811155640664715240888371428089943876652014022062118467,20874880558931821624253188282004212248398403156,552514816676287322310940255,2700649695394573055267796841250012818445920,30830530399284352705286530546439780,4753999269073784573876213421669,85508105368150104151647735891403807691071281010283,307089591692989752648963693,2060145019929749903983484868206,11330090843867727913684477621544689946376312435,350926333013140101358080030046031255158,8386827364323144773689526263176858012998287635863669151351,36997412993723310739547111274223231,11182440455692914820428643752112022637628249006294805255808,180781498580257865092398186884493481608,32291636445128713828308099138688651,200727544861498903604052904536343156365,3486193907448908474843516638877,348266497956345952484279488070262593182,3288099321908715335158465959589,307102726693618923415803558,28558870808275177769406969051879079,1383067728422789796937800692584032127325867,27748455833808976500777612638623406,3307908780684068553995091121842,3387302585072822131430645241528,4991683760158820860556136322750,26936753373896624423361109497648832,25151990491888110851714699422799557,8386743555976108187566702747909014020436760605295679051465,3379506133955632696903171243485781282274291828210581147962248256350872479920821970,40242836246230291163457577316521684,22123651522614437766670309037149204927152133850,2341268975356205878203608182898916767241947,17841979203952962171089765998240097505706284766,2700651024622568840187506703956555796485856,2700651024622568861949056900735418999674593,26936109645075900823669787071518436,923179082040848667708503894229706420090056096976757762829675140839,184168653947468969907482902356989914389424039925481,43242859928264339102089824987944685,303084186705946492017031807291598575343,22123722304672342409354430502574941536594040566,310731423766811961808787191,12489800319747866628017232672046712051820926712,20608176068576627000864955311593209,168822178353788191757392843647003924218,20608176067368439159115060080809723,168822178343872581299343827830370244348,168822178343882253591470572186509022973,168822178343874999741332910642953459454,168822178324069168038586445271788689151,20608176067368439123077460526339840,168822178353779728981435571869367572225,20608176067367701181245925137553154,168822178343882253296250602813900723971,168822178353778520055615952842146420484,904025729798185958063194807965137242451791734156564229,838176311045116089845624630471699305455466145403639560,1382991289050060581033141223826474339145481,168822178442919874585940223439740868362,4991675297235325671585865570065,307095643360067401065305874,1524633828094222029504603725726739492771604,307102727774482833988261653,8141586158628819130934744450660123121291832237798641997590,20339662694106804660031618324436740277178472223,980516218044207988565208045344,20609037850156662087422207643227937,180795615781165130381827477201077704492,180795615781165133038158619416132884269,11230887668606054399211762101465050430856192985217618024248,1481077684479304748083651012548743569512249,4575717769086439512511479322426,2177975977045296821475761522243345920300859,3486156429862948599618776078140,1524633828094222000489941603353641806370624,11329464629925234794331211850185091446994999105,904025729798185958063194748533134729157037499523274562,4460688102808745235149595802857950492928087875,1484780446829603364548063131017383164029153170867787589,658252848312149463256795434272008807544915342704485530182644930375,5796836161703098140902898480232904756458794688882501248876700632356680,178648601638898888922437870622380912056300732687489045949314244749461698899149530340964555232883038471325482196911715502701897903670630127434,307100366086899813547775819,1263271719916741504847717972698755879933772,181244044937473800445988390233830422494896011614029,921533980223490310388024151605154321805061816319459314676545361743,2177975977126178853743753803146270494693201,168822178442911411219633093709824005970,310731423911032703000909651,26936278010966315509361283783235412,91605277254570223717237623772739185446102905142063783479875414,310731423766882330552964951,2700649695394573077028165942005003567241048,8631775235681387348429593539800213840495254940630431831897,20771703161649568810587267012695898,20771703161649864030550040403449691,20609394425247961351347231468230493,170161792617151963268146231800584148830,168832158973174973033452199710103115615,168831509619151379788294368897938691936,170161792300233266368111272671420815201,22123722309989984866267089527962498391608924002,17841979225223287411462933507314387286301841252,2700649695394573056479378992011259390990181,40242766921588976751982916153120615,2700651025271695108202441393321888502421353,28558900523671823842946676698158954,11329720546191831429177296387384487438121703277,1480962036369759653480730837909009407907694,168822341306391234731265132677156345713,28558900489820572638087370983249779,307103317637965220652390263,2177975977126178853743163345087556204533625,6228813244119153518723571763990166960690552828405149964154,12162644961837242837086494082941278142577815179257053615997,20989997063557041210770909883134529992980798200603728685289470526865749458523460777278547614946587031546793896903910501897106148405909380,20608176079459025755046030674499461,168825992159932977289641647120147552134,4714342874379803979978128136071,168822341306323534147424886302809036680,20608195960244572039478378723547017,168822179037181870983875890210017384330,20608176147164036831886691772700555,168822341306391234731139031891885168524,168822178997567789726689678217716963213,343626045086539456030560903396578105230,3424326295380596937327513257248379833487334138752401434871105872336783,351601413061152224214249216136198592400,348942957069582392468441602015637903249,354259869052722055960056830256759281554,343626045086442728976826373774516524947,2896652329410065411893122951473871625197460,6228813206115516428318190507457458707338423374938097653653,20608176079459025628921049973266326,6228439048539856300174950613710634472775199605318345660311,20608176152003281885196365321377688,168822341306391234731265126079012575129,20608195960244571913355597045569434,22123722304672342409354430502917219509543114651,168822178442924711617564414644201723804,20608176118145094614493343409149853,20608176151999740110312221243643806,168822178442925920395665954895064504223,2700649696043699287013628272200008152389536,22123722304672342647048589747919457661190936481,20608176147164036831871297804343202,20874880575547171551743081870359819932884408227,13167962004122125993604153835574348923062388541246444509092,168822178442925920395665954897480652709,168822179037210885203528626911700850598,168822341306391234731265126083308033959,310731422901973498258266024,20608829785553541690190824626722729,1496748683380823423312947943000415328050303825649211306,760307501042462914639459527770323053570053829772285867,20608433644740970368546838445332396,20608176118145094740609528554330029,460792300060249239861774348177007928673109603909330943355243304878,417983469899142690917182318765521688584947288761849536179060447151,2902096847279968426412012474067656141543344,20608176152003281885211757947164593,168822178997567789726815772409139828658,13069882280005119743001106027832771724129721710467921057715,28050395789628903723804940300043905764024136375175848612507921353814415284,1383022527611862194212028526121580369844149,168822178442928338985319062287992526774,1382991290510552544545243182284752110557111,3298179350409077466809254385592,96623378595599631876955210676384084783382627897823305381975996,329669314529127008577261581697711347645,20609394425247961189200049207187396,20339662682806987491998314345170011718018144198,417983469850057935182691926622460972989450019379888495639469856715,20609394405905148075365978385356748,264591383386728854331921858504460057836228812694526519107780230125250498357742808711927761,11330003710976084910948662339261036257350555606,200732819238884918937041060379882657751,20121933111609366092011458269386712,12489800319747866628013601467315253875545741273,6972912264974108279019063842347522264869984446082163424244464578825829613587681178272616939635638887304501219,110351135219786963432128543932543838337535635134436,760324676095552280681586936397306681564510238514878441,110354703344505121833886088583311677182776329902060,191471522854907591063373395578378024188335582451693,20608354416571813961219041644517358,20608988302330026630411814737287151,168828832142977017508632364917365151728,20608988302327370299265200561854449,20608988302330026666449407849273330,168823639380576855989172765896904808435,168823639380576856284320627092839733236,20608988302327813021100954394007541,20609315114873620439880902889707510,20608988302327813021100954393810935,20608978397602705349404618698266616,20608354416571666909717002950285305,20608354416571666387266451968104442,20608354416574323276894607799195643,181237533163437953995892217248834483782802177791996,168828264265234394896695757793676236797,1383067729396424629241765482611514001332222,20609156662172713110982586842748927]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1864666415730840143612648484242062980880276018835789999410761397281673703662600932977284850976591142877371732310694830901625595292807270881333205793936779281048366135830464644339537392778003378322573042793819034211402837775425978647618929565606633043030488098833637901211894406194165433637278734569505631470232428049883185121119886289215824351857307276628047308965305974354532364251809863030417478593158200812524588083464554769214625946987655947624084927470769007008355063910973713735727129213542206606873290807109281929416364509836259425544921988233238590086304469719913229139672957916905590045510254054208655741019208129842711151054841311636931970031930594449436746240348125417489542091841081171382806694295420823270004597380341261774297182111216125635577395958809020667500442499024764101738651151599636893194360393236257276951429567909085107273878420766016404324538829628036139569237080979482743246748351435956170338893691586524840185054706102018370606635003511166986981923792186883313959056276107877262308085147739788132613691974514104332312180426771278919345047471210094864291597052261402053875296900341792995520148267206724575940618502331267515771286532069891957703696832424472338884628135378909464544342948597323798858641036006982427950942446064525887663121975755511505605316519329010017187876725730656396325636543101670642871537777465995393443126964489433940278672668860080664402825852977020809515247721956064407328048076283781885461494295602854159225332206673187093289428888834495314797540375701466613203018400423008713791120329429424189125022549618989027807388779216006244582920081009130244573033842239317840748937258694417714373069385479453478162617021779305549387096646421793750702332787167134192859322770308441435382288449837624779109183209616843769473662648091973736701831069695279531981576675254080843279115627917680721558190183641961594492388178440450482905363818254330485297666115986707232498327977661962608005240509006641202150020764442576539030392626109624839215135914989362521366090471877452274658664460950151469234025076401695331402730999375921787271409120827496632370772029269052252414458061297798386670783139289960654420275035713325844505291158082259690767333889932631912129776942446426468422679786790764983751867479291164620003389969675990328386750273021385284978354908989428411539632114177751166465014481348664840719485340409799792884591790531707339184531235149320610827556278553656255855698730219498325369668142690259150355848952276114076200949716982182038651689647986340398754572638498255441251527650056680094643888521031695713371053738350085646663672322688244394319022417461517969245366908800036070748043203477097654659275539297522668930443378944372531621409229155889059541192839996944480540297037034539793045120520963357961143449479990467789058750652539413093824248665616983146667568224630075171343153563233794376073128887662767754889244680865210290688938933326601890362846343237693449389513894215007975641108844873379405043822134950931725465693613604477890266210646958305625703824348392803944268149974997706322270472269239130794122135862693123958643371585475080904490838450925215676085356319868059157274543735366426185290657542819808249548207743434528652853836419428869136836224108764421542285728469886746184450845727844134467396751544142162573361019981370378999011521628355086323893961166997814771735843928802145212404747776434151667087193760946854428071248494133438281628908224851859751177063906860981636894341184928147427638238167716172566352295003421896088265414842791077751235131284110464371001886523573679183977320050317625502351757271770759790643967534807997754759664517788388797180353113417174703085171170548256185051417626369611811145459531595444217780561575157588620966890272292095208281548590195941042251517842334865281874840166872509226898800968907573212260220309533949542736935085967345720574501557719779921175286795479258632155240407565691109057238793539501020953462896134472742524120107756437565261686002159892836536324157297046233444137302499847139460080928975435672652964076978605)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [51025383667046394807761249068605551820996451053584843201320960,1382991287021581874521524824874190039685123,20608354416571666909717002950842372,20608354416574323240859218006022149,1383045128463657861191380121408300921952262,168828751290655310164034680029366982663,1383045793158508087451970493742538407581704,168828832172687578156315582953941374987,1383066398788898234358889195698081517508620,11329464623280799003302975170260316043903997965,168828832172687577565857524239651215374,1383065069560902447027378189871002019174416,1383066398789046788376956839820155161155605,760341482561184512426512629633255422780942858634500118,8141376650546379177017126190791409834591580829625416587292,883686971291799192695646029586637911693633166180268042593209784349,128988849100663501673904672624473657025350789601314,3288119874385482498208415914021,20608661482532877578846217941030950,2482868981214298684908311384254845649426472,168831509421015682947571661931856042026,12489800359626816159376453652197155524783118382,11329726021952888870247489269345047591824824369,11330134405994167371475478588906743922664314931,5397725662351834653604645378101,20608988302327074898894529489049654,1043088755103483468500437877823950727346448019424411077943553004159507971423622948679151261753,30506011845625926032568558944950330,1393965406418228806918339477766406732683323,170161792775660278305384639370752432188,170161792775662696747319678987807496253,168831510064865411602769660455826233406,1383067730451337807540764015393537142429760,1393965406418208999876677894055665813952577,1383073047606749469278286647425976703129667,11419364609377643370758853189154214523864258629,11419364614695285817742603718825974729155188806,168832159131683288365928584448145102919,11330134405992138635297992015389345466542463048,1393965406418208999880219668917818047862857,1383067730451337800287209097705762094192714,1383067730289078530715240036948855913715787,168832159131640971239371076444197623884,168831510005409222455956671500292331597,1383067729964252950997976107766922661468238,11770332094436563569597013094417703052094450883080255608911,170161792775651811249224234569007896656,92816104214737847633240239252991164074050075498578,11419364609377643360848079319953484549623027795,11419364609377643539118698531965931910145153108,168832159131640968287387621495626274901,1383067729964252950997976450044895610542166,168831510005430982825057426491041126487,1383067729964490645157221452283047258363992,760349525548857154652075476424461379501505607986747481,168831510005410434038107432746864875610,1383073047606709863657001495323777676351579,168832159131682076930883394836155078748,11419364614695285748426424295234290076645496925,20609226025508066185981348327987297,418006570810494475696123666664898027697924698348346426957523851416,3424197929551901910387993819005665835626119326762277138512332011608231,20608829785553541257845260398926017,5486522385928107492499169877054231715665516738,92810974411720284594496646474451199165949119895748,168828751211424727879597649913987995850,206045106109574001941161993797450373325,168823639380555095324725947350716815570,4991675296792387603650521897172,11330134405993599285735957130122426039106181333,307089591692849012475730134,168823639380556299970540613720418293977,168831347785746478041914672827089688794,904025729798185958063194748542806430933923903381444827,11419364614695285817771622071071801498553194717,168822179037210889926075269159603181791,273225233521639186432208976342267804484778063673498177784428121267323730663654,2662075681685684697933504765589457500890163434426244870786750570052336551788208298574535482243883546954536993611681637223736593717486,20609037816302606725262097200191727,168822178759844615819835263152668580081,1023772406735364766994935842199919654836276911556729074,1393965406418208999872545318938211407632627,1393965406418208928541789548698219275622644,1383067730289078552475905114271354229102839,50359617115335464459141946250836441629313427850766268592215447549158791419,26936109645076196025618161952790795,168822341306391234731048953297972795685,6228439048539856234840736164900355426563493060235902425383,28052081011757850110586991162433862397115100236024552325348548554824489268,11181847812393847762873588229293301803131580367581039040823,1882534243057171955909834409636844549537565961992883240636457720352595526178576727,760349524165927805507396189193905303287866198158252414,8478221264222026838672340128808793980765883279839783731567982752065431794919549505273004103408102,1383067727935764378439499369022751108372967,418006571644372611068828302600956622100606052041012100944100760044,1383067727935932740709630390249251793279470,760353179704265882196817647499237508118072541679360496,11539129032577401237602820913358514494834346656363964606631824075534766828708601341605216550729200026251065016155711552020404328251882032634706106879]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1516046530703721046222086756017005031984248329678276309730505469781566491999944811816768885075429149374674157743874776394356409743142809549040750462884776906631158257927262462355772574037685556878878629889050934167019172158486524941245767905099806142096019337729937501058419455547423866829465544959427975430401717478534053810636540878305219718842900059453862660535263468079934550221032311133088130234040358012967649283223612139311593876803125594996408886465223239212236142862330372728290215799231141291997428596094689958887193963164696676293507868933002166118228251310763327085143118052627656865665899662632013913116922826554381047368782968148368317867833020400413114318104766584105164690225849975641021930116586064882443980682947987555969485855474533905941457115955458945838420068670768593870244774147138627935867240457843501291585821009548738711341087831852024002962149911773996413674695936321878646608278331229957532727998321389683278179810747539360548824103811464992269156383185445782448847326556358432017417812408169486199495323485335521777118911723754319508297716510984237831907105962506331928081656850879009798453249642380062254508958115124438953460857090344700175688077823838489397730808183966339883500176443946889466903066787335893056099210860870506737485977731297421076117459361601692170098768178432922545270771210589868002088320747070188660722442308516169680198425104429968275791211154912186790995490676925624952424643094447360267495983017131619417923722041329205777734924494793822791129814439711787585644683294693321204586213171178625064346041377665538678944925309744968986171753879256055953306424732404371483777221251302958975855512666415362681007542088146838357682760351299824783760867854165399963876741837128751409374860952392920709251251128498679145139541896046118284044328931249426882888948519661081955267080730242640555796167913338509184200331048080667230484871103319015002910180053395352169384924579479233818869585150096442472576160211524028960115621288768670612395556554110546583919993662134554715653800034894327640565620101588503803233167244106020310508446705783374474988411091716571448373288950434556520141251755401156662309678231585435027529922548936899172257917506954323460738092794267417216408913673245760379392909713983475005893429854091800769367789106307859724305104706543617099107912364847800119233454857109387150230227254911211635508788531945529749867543811582330028941767483728793394024273184127277573443379181153213009121150031880009129090957295861127865901487659413267682174717288058066522424198687568016887094029797597542919758538160902987785122065690415960528428129152899548089732848593744245361880355415291882550130959537595575168618322038103872854218719198865063534793555070374187668574041894947627647605311251480442344675280245424663282416594883315803146887462716660602296340799404893009055809918638663875034645739619852810847867632502718276641795040209870031905950767911599026798252483774089649516202313536446568706804848066510923239819639122726109335517952589516694638106514951468878408968338288519953573383363609496981621058180810723390637320888497000384715211455752081184081561474363373823426437638971242015274819296689847096819217411731893530248319557414183287842112484244193958258144165105460901902298528399604994779849448396777077289776034480821615214877982)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [200727545010113364715798584118982318618,307102727702548385250941467,307099185603391875474266881,8478221264222026838672340128808793980765883279839783731567982751497355962545182462841207262386979,8631775235681387195964482425785946899451483125738699004710,92815613549338165932276914228732748514691194493735,37078760484187058052609312118741934,496993401694581466598937964389612001542409205867354724868857273280,1034939118742665274979996213548451444921219210994764590316736317301471436271642692526094261216,418006572257466620445125487964156891641508738356163703610959993832,51026438128747716868391970624784062345811709092866651434949614,51026143868652514475680495151399350148205958543311241999391733,231612230420841119932029898973429436474829668666342175017796882177902269438975]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 15725857046891443023480997281787228695924480570195992168751362825907614133828861307238791765548093263247752817271952736950167468451186552354460924894003174308195419904057115960341362480915106725723528828442540592137619453530165043327656955125238199306231991908570253789713471584339182584836162821538246510991747626921655441660383899292288869498027174948239791198524294712286919657877581402442346996314834300998537020565054449986914831267802318523207308236731053902173563996960804897430190167015530706506151978403601147797056057245822426332468885728346921229898202871331524483029155148222350080692920990412130425563835743831699672825808967092680050628935983034986584473628717572485269259393883464987386332301951117550922388737157966602273717562254691994075230312821195970916198791571649408013648041001724712673272158241063107490843680581415164848099753283436246445194175658734529794801496956403068324388375178331731040658267322651582396631563548798030041488769890677129968020455948654692731768694795431779058439863852187945922727998064153092349934230039630507718374643087024258486562637664336388960538971868611202631537408264470665624674679216373167875286201975562909258814222265498217988195050533367689898457524384203087224679643027338597494505043104558736580485943871791430850308269069985092452870744138542213944686893522012636765370255345116206131098147313845961159131783406559568411418909321880884384646203435669625348228351197871141609891459155196533058407377988387533868788227249563028339114825322508416442089857701921474369565369133537471599830780574267012611704123323650434332135707923184359106208088571296965225718403865204021635233822711003260658980714943956638318849202762771466109421322133130555049697744663971813389836712124012838524839381971911493100907549156264250933583475592181677066163279480724483787486269869969978419743860358009215206285162502732538986907695957941167289753168062817015168774226884136540599859171481772754198066917184393614179292387210396652779027926652058340505414624674646530994733052185801488632504353486140596920697035149290715643750774038427637447560158223584033167356317908806212491674591922654057014129020520547156170939218052468186702913039688773250180345520189648289472035551786231411747032215276379544386761012189271007072517414112451016808146783188633630189597765556804416825096102068554565187619912711470946526964126086540708270101527510173357918787060117525995487876612141323945369450173350461385010156560718617311156785835825197462484173834469085458298205825094051870736873925012094791974125425672433805633344664623439679554638575920164066582825470538538997649094604103842251723989451170247005094950108097420357339054114314892024084507073370398307691467055148560427163880529171361389827869395623724944000098543050957527201389111335250405206846836845080324899004535076560439746989491093997)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [47487439157657456797123206459105932825951515466032402918755539924144299020,6228789297779755023058852822834950068174029106873940155408,1383067729964490613724854147716378148478036,1383067730289078552474724162259308775742549,1580431701878755946094407624953704173203978832291634266,11419364609377643301395525066950638291171843168,220672456268730870334405212414583118989,110354703344505121833886088583311677182776330689699,418008179416205210040058626861068634169832151811158886106706222270,6147285846682603348790933426992637712173179281289722317345019734007107,126335341643391757199706569036676201772609766967134349401870066909251454532790748916587955,168822341306323534147406871908595015092,168822179037181870983875890210016894389,15421794621533366222241778022903497551663416341980496082295121055209078948412489047478,658902057888150384533249464,1383073047606769305334315475840407491222969,168822178759844615819835260953108454842,14117646591067907323718016650288571,1677080330746432341584870682783263109553596,204721720061820353606535675996443286973,1383066398788888328420723273426623975103935,1382991286940432429068355738531046610935232,36997581385003233618570839171800513,168822179037143183881746559992517664194,92816104214737847633240239252843554092663380123075,1364971656786358369491404813140109638225180796182339014,229801543341939936024149693234538083601033281042152205081420896270470393109961,552516585762063017159105996,11330090843869107285917929510474882954271563213,186112527843532959044182324624908099022,1439800539547199471894698296217574672821794068941512143,168829156453515639215261171151498649041,3942718854348791455208090819484890369120669554092385080315822210613267834964385234,28051959691998249716261839872238706599193814200513944963659295750256598483,168832076863005829582693676738875399637,51428246199600984296971906845305277605886031303618850047139286,15421779800147158553134027070947311052579511064389914771256519971444217237919754624511]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1941621560288692414248332175608366885429873540097684528164059571287229366383548951950644920616785402026781723971351554367459546243661685313071508440917086860132267304075870947538022913816155356288884378734855573916764927795509324211640778841329712977512479385351417672421487875320260463499158099864390212992092793980548145581644516789705329311951114521244153722522049916992570454483600927820207265900302820450220058663365232861096365014726070719557750709019781656959427042786770779546622067281763113016445613057864141470771776045510768610922568657468992323437877009567481222838523049174344890213602209963923891859217159418336934558057259032540575518785587297949098922589312378097918663230342929409914665037846063366102754254903125082946731035854631077079742132464410651618456322618900891387848267512850588179586967936360902999248394258895552629165653558189952088927142493631011436235724926692463470685333949424644351815910727738321263294751884135581408118857153134070176981603670740089563265564503940378966276646540643788439612851606869637865811251894598877997132152826291240939876425623422842224971147397816592151103356564522277486396945849484475651868244899242841345384769400653987517588666132133830009197965844151723245213645731228622792114501018929629907801692869174734735486411605237857453694148413823226878908973206949698074646279608446324161285256495908763257537404224447810281963203703506911607451264343640401131666784512714969526885080049871750877847858780658296903638079063262388461631505611506682797821793546028893636313547124543456689218713459610335274643213865064569525725383127264473517550567429086868531785792070596767968737612153834601940370557132865030864088489825101642494964838068862343250457012905951349382226678702551192421851653781606870401813376980309101648196828862123136900780259174971105899717349633349467468287005287307221486591699053093033601593997963494456354676617828453152634604994959073718427370743166473671569122833669691920692282418287647343385675953166573762296616727331139990833056425469295920561577166320566863269952060305641131452410536571071360151857950039519115890834131905151408072247966269719494022525239607309009067601223942788124149797830234370413353505996911403096113047431961591711104482151134943271636821143973182142617619613881300195922496556210606553999690859228536297986538282674517402192567345057441232113629337360655894548111340703961099214808816305564772616742590583472559786312371572404710644915754567396996188079984992640891232517918792495338751581386218023569694965949062893576584828169147678343922285630474855617808065925168923715091677049066645042537798642474285523210046036289208370716985939146753320502218979440876356769432903662650642879865172777873876246621004842458280720872562471820894723320955982260655175127016396006277997413794575143955959317811595711007258235230383094210351952942520120595780731291128114802593333314074070856783158317012575795250001413572901807365713605208183356495049251161356002983177010262916222943276)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [168830130405317431198851884505102851719,1034939117892414145271169436639439548261489345851520291587984878759928819172483149883963973409,3773548325494663492370518089509,30506011845625926014483791153504167,1383067730207948893505869826052954172956586,307103908438293086831124395,8478221260739914251304102181501005189735908717855658831769153330146159870478395140865471602073516,8478221260739913932636128981388914236794676849253686013593928770467938451588253606151165027917747,8478221264222026838634344855433681205564975969192560145561230700471947573710343143590863103434679,568963797548903423476983141298488722683300958261240673497219784184306454082163456900482354240837887565801,8478221260739914006751209712289200455153988379506797445662945716313288619143977716152941802528746,21156353386435786421042077224967422310418252184057751622538440864028402217780241662221525870303925662825346117341427427024895]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 501266179016160750575076930077039704206314478197546985867493726823319773963632395576934820701957941008191476508195802289683083702335294718545973600907921421436853340170063306717266568781591700900598778196889069506683246387803538502992871390708139114275319156867190928193083690496654278008968719537973400515347397250112753586618080758892562595069148477468397990374181518506282457838316512455252218854255725019813419538082038008789563565642510029229778108665089923010190295589452548680473740952498142659885821495175609606613651512541596718127396050884281343287775230563437632805720536113985231496518321814945119681092320612923989668273369265188382655420577766738698767762973124940586036910384363767541928802333302922474389335313013242261438390562155719231975117002285499349921825513616447660904662580866567799487393072900448323463573774168937430438735939524860002953920201623431374253624441983671561320590047497745336749835353140681613298842983286401488073704743771624382513900774413472424475147439701962088077641497280033046499546306917845609987893347591885650852569982809912474140893469888227418871226497364766148736117940282256631934689723197140247713859925367184447754420581999015831774769134285409046615953657569712510126744932713157229701836552755781714061125718507216903326068506941868696144106190009248602902061821299722402733726785035941023011048819208918713230175167082365435735929467858090223409311499731501410249970061228895727802105874965937203810697308280233628210536992639480535834646572044655452394573381401708270242314573508712650660862523249572304054654973998729747321166517115946708113074102335854288681198910566656914864858233100290535265366720296460322246418942028093161732318680438089145857160950582451001901356876467893046231536354631383100797606395578152655358449481760009084892346732479926782162202529619607657400154980032699801623087829563144546768779048818119968350517237269945217233302672103044877529336684065007081270668288280781852839305710650499886312595441125850592142404248781492875785954780587468053804432152233682530281800327717839559960026164926570564423952207963348012027866034534109629347446188533724989000543005000832596250738181490940489142096649690187794819062897621555402886788156274928507120157913960383507637732387494978936094953855916588996340573898639973227178435503160932517903678772066138226622195535146618141759390519656895135825484289582753105862713166697748856372113299990299865567544079796885057719247900506163244430770606868560922347804164696619182624467989960193383490140548914717017566709507273063711014000888534704528953444897665380492622866003279917093151412902497992505128335884425064325592719732934261041865872178199565914760028558515595763052452651924321812167292864890270310589019164675550580328097218160111295072586499479304722927710185596867267750281643830152004709927266190784217)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [126335341539601336092604645563625451949217036821757380075165112190342945155325055136276500,307088558873510811219009557,307088558873506413172498454,307102727558389216709976089,92815791955315706616874436582108225527774368473119,168831509886574231943825544537742516257,307098594983131015152934946,168826235994547749209194130202132226084,307098003750571933954220069,307102727269976308206280742,168832159131631296880488400091336679466,15421794621538114623728369930789252663696662935491782769954891411706028109508288553004,1383067729964173698650009439309835870150703,11419364609377643043901572107724263791479136309,168832159131607114232025461394845737014,303084592433386069935042402984671846457,168831347785736806191627060908921331774,126335341539601336092604645566437716129306694428318171581005465306894437517830067134242941,69453588567981375543305909963073130128621472780399756021016629587597674837674100073509214039247528065,126335341539601336092604645566437716129306694428318171582546928436771964470050058231980163,168822179037181870983857869213364396177,1034939117892488260351348156743440873943696309144116560572266053338558201970250434571965407380,23071475842166824930080863030421201724888486094956642710563775548553916895416480440711,568963797782527005530832681560444221876483788521066334364427466202192698458114064982823223079415201243547,8478123459138377625971835468175976165283689174415236245356426651580972733463339000853009868628427,2562385144523423956261063390021710680197112048265220267656425007871083855367276624638515401888815209782493069360142328319]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8044782651211518898562305599508743313066331630035924803118489141248043995957920830925106783949428384321949734053724418067504629002983116295790174130937104065416619856395244188184829766810102546160149731008228346841299037272216210861757207759392526623880057139277357525016808194519202617728805547657782902881270444046727446042709739441596184660205277454277794247724275144779380343835032673939850653776721003891866201692392266070746911346148814806670652186779616592483863347468567066911765795791949514144093255810110560650877455536067352463674290791452334923564910495412478516756224012682655422423632382890301071676837189924888060358164756708763927632353763187894475460609380064545886749709470858663045755391831969277962598851936638616812051950737411303304447610198894395229974089120902251097878282419546439910657024354948386127342001552002866455211030137058106860467992924165442771501239905906523439692652088291043018120521537679210768103015262834093152637418558706287878425297313578705495981734817393533005993274826825675507496011828966017998172624929782664297420080450671554202349635029177918651857926509867290646660497301820396422547976726986461600479990781168427684597069747023562394223269377758882733213691279053711247631756478710683477571743005561376680082800463063384484320287029893803379263585274391425788707832765609963275529258326440591061230483008806420461127789375903841868320056531326861496636114385465039334645737479382113931156043938780150483994838521668338763431902288013953344231460755885186792854202769618303802618436257249511895254917318130733838424803770709180426942583938004808084402136028985451657037899552872430675051433824617960602728387601520827741939012449327994541462181736724750296171093684018943141821553463125263301733084906967029610881344603697313303033207423065038864015660873978022674561246431336699718479381018158774822622104336709131381096993306769569555694871126052015597548005085832762783138439052266862694277178713621394586954193389361559605149499990565410978150479831346871531132741089496616749528101458769046583979504234590394906021128077178110498937086811618105105997883243434010603827171167349949135282464138635821140258661175273795202091587625576989197822169284184525641898442167295925642651731466381499601362689462008830067136634339665947269417593049553552500047714180270285277959048278315789382749826456828568362585015819907021796278499596488196380457821041468370271809645189532954915489868790271235753742655849343645547583522167697111067089337591651015416927475164118643507797594252777696209201035759744156873114296426400207333866560421303662149594752909436726091198694244365551717687734496092095728103813806331532519173989029284978624861812114433598264155846157208377832774650689940285836018864875746238628434248951412288080999722881809521653365444715342139974352088361937636456377146872138522058592126901124860070073865032984524778954294808911788553739601248053355543450384891841044868902855298055969708539766845404915644859058636402369047736991899917)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1882543288761397243925998293811462103474538127683166025670790111344945509555086105]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 282 s9 8704 (Replay.Compact.unpack 282 8704 41352705690182713004356732958516739441698727611719909333561492617627593927026397234744626886256359039534791455592732467013236364871054094536894317862968846742301074014364377121388059564667111765824815363751825401558204446515637272038948393533640458015876774061849888544503349287916410814969154106772881101945086572982462802485082680139731381778590781887295379039144446953737390161508501667137877260088669168012771274039522196747202444461684302899533900394946740977708043493203347270063910125070406604891184744409427575864853522801860188705597277328573759796895353935372622868907559144416563094974882302865024024261073427520281440763011228194899612568935768725236573137828362775071510132506757085717042765124469619351976437319727273102685068189391640277688289337460509442560081847416117569347676856095517562392317764192523098220947878198623216001933095360517879457727578539805344483551541412614740115815646883535903238070358365478281986933345648927753863247152527753199458646249720129061277990654087473364066535483596076209038677896059861927998292293570898153435471269424588559751949147612516482055037976829936855616748214815297418831729846306470865185363315269822474813931288914816441759470033468368094766959207625114455229042144245212376846644289561870912251210216006603355375101163481285467677313136421378819951119672693391581480676231025695150592431816470731937812392493765838648625277347938883373412168535982413486223309964930345021091554480311398071953654630283446969099012212507815767124058261321157017518145473267210278334755377156546206842601640035245)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300090599845865852269834751029280937857370736749836062949384 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))) 8985
  rw [show get s10 8985 = 32566525313674753300090599845865852269834751029280937857370736749836062949384 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300090599845865852269834751029280937857370736749836062949384)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b27 : f 27 = true)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b52 : f 52 = true)
    (b56 : f 56 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300090599845865852269834751029280937857370736749836062949384 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300090599845865852269834751029280937857370736749836062949384 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=55 ∨ z.val=72 ∨ z.val=99 ∨ z.val=105 ∨ z.val=112 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b27,b36,b49,b52,b56,b61,b63,b65,b76,b77,b86,b91,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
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
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b20 : total t p u 20 = true := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b27 : total t p u 27 = true := by
    have eq : total t p u 27 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j6.mpr trivial)
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b52 : total t p u 52 = true := by
    have eq : total t p u 52 = true ↔ (∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 51 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 51 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b56 : total t p u 56 = false := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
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
  have b76 : total t p u 76 = false := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j1.mp (eq.mp z))
  have b77 : total t p u 77 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 1) (portPin (p:=p) (d:=u) (t:=t) hp 12 1 (incl (by decide)) (by decide))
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b27 b36 b49 b52 b56 b61 b63 b65 b76 b77 b86 b91 b113 b125 b127
