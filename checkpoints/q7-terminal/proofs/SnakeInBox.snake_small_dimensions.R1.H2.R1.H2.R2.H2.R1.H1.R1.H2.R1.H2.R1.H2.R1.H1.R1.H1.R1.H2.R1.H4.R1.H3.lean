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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72018749874179)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4342021)) (.fork (leaf 8246941245443) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (leaf 13745036271623)))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 18143619719177) (.fork (leaf 14844279480323) (leaf 14844413698051)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 25839664226311)))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (leaf 61028197326863))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 79715733987337)) (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 4325653) (leaf 30238650343447)))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47832447000599)) (.fork (leaf 31339772583959) (leaf 48934106112023))) (.fork (.fork (leaf 18143619768329) (leaf 48929945346057)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (leaf 85214231765019))) (.fork (.fork (leaf 85214097530891) (leaf 85218258296859)) (.fork (leaf 85214231748619) (.fork (leaf 85216110796811) (leaf 85218258280459)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 45, 77] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (leaf 4325661)))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 17044242358287) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4260127) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 53328528793625))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53328528793617) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 30239321546759) (leaf 34638307647527)) (.fork (leaf 57727112241161) (leaf 732911280207620468745741565960)))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4358441) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4358443) (leaf 95111044505643))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4227373) (.fork (leaf 4358445) (leaf 61027123585067)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 96214717030447) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 4358447)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 63225878470707) (leaf 757673105447744465411428859922)) (.fork (leaf 31339772813363) (leaf 4358451)))) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30239992635415) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (leaf 35737953558581)))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 31339638497305))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 34638576050203)) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (leaf 35738221977645)))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 34638576148527)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34638307647519) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4399639)))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 802244386511778662864833232900) (leaf 802244386511814693861076803650)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4243781) (leaf 4342085))) (.fork (.fork (leaf 4391237) (leaf 807196751205662003570263212038)) (.fork (leaf 52232641437767) (leaf 4391239)))) (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))) (.fork (.fork (leaf 4211019) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (.fork (leaf 61029271330891) (leaf 61028197556239)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 53331750412365) (leaf 62127843434573))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 62128917192783)) (.fork (leaf 62127843434513) (leaf 62128917192781))) (.fork (.fork (leaf 53331750395921) (leaf 62127843418129)) (.fork (leaf 62128917192721) (leaf 836910939368709853920291733522)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4391251)) (.fork (leaf 51132995624981) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 68727329235029)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 53332690018391)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 46, 58, 62] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 47, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603545)) (.fork (leaf 53332287348761) (leaf 53332287332377))) (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (leaf 68725987057755))) (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 53332555767885) (leaf 68725987057749))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 861672762837928402911926845468)) (.fork (leaf 4227421) (leaf 53332690034767)))) (.fork (.fork (.fork (leaf 53332690001999) (leaf 53332689936415)) (.fork (leaf 52232641437727) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 124801751228515)) (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (leaf 61029942616163))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227497)) (.fork (leaf 66528037642281) (leaf 67627415068771))) (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 62129722712109) (leaf 59930564993069)))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856700463) (.fork (leaf 906244044492244896076461097006) (leaf 4260207)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4309359) (leaf 70926084202601)) (.fork (leaf 62129856913489) (leaf 70926084153425))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4227441)) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555347) (leaf 65428660183091))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148440629) (leaf 68727329300565))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 64328208916533) (leaf 921101138131064978430174593076))) (.fork (.fork (leaf 4325749) (leaf 65428660084791)) (.fork (leaf 926053502972490749277473914966) (leaf 4358519)))) (.fork (.fork (.fork (leaf 4301323) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 137997098901619))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [50, 42, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137996964618299) (leaf 137996964552763)) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4358525) (leaf 4391293)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926084087873) (leaf 950815326183454880137596371008)) (.fork (leaf 4391297) (leaf 89619124215811))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 81, 1] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 89619258433539) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 960700713901814876047806603268) (leaf 4505989))) (.fork (.fork (leaf 4538757) (leaf 78624276406403)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109412615250051)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [67, 81, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 970595771292620742025836265480) (leaf 114912455172233))) (.fork (.fork (leaf 4505993) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 111610833232003)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 84, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 100, 104] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823))) (.fork (.fork (leaf 4456847) (leaf 4505999)) (.fork (leaf 88520417992841) (leaf 79724190703633)))) (.fork (.fork (.fork (leaf 114909770817679) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4506001)) (.fork (leaf 4571537) (leaf 117108525670533))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1000319631452539333066965942292) (leaf 1000319630567095617528907464724)))) (.fork (.fork (.fork (leaf 134704470073493) (leaf 4424085)) (.fork (leaf 4473237) (leaf 4522389))) (.fork (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)))) (.fork (.fork (.fork (leaf 4489629) (leaf 4571549)) (.fork (leaf 105014166282395) (leaf 105014032031887))) (.fork (.fork (leaf 122608365592731) (leaf 106113677910161)) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 106113677893777)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 74, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123708011454609) (leaf 141302345244833))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 4456871) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4506029) (leaf 105015105904783)) (.fork (leaf 131404458745999) (.fork (leaf 105015105675311) (leaf 1064700371882245078263190896686)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4456879)) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (.fork (leaf 4555183) (leaf 4571567)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 106114751766673) (leaf 1074605100974805312646807699506)) (.fork (leaf 4473267) (leaf 134702591025317))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 82, 122] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (leaf 4424117)))) (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 136902151184565) (leaf 1089445269836591205483652775992))) (.fork (.fork (leaf 141303955857593) (leaf 4456889)) (.fork (leaf 4473273) (.fork (leaf 138001528610971) (leaf 138001260109979)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 84, 76, 28] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 139100906021037) (leaf 106115557138605))) (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405487)))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4489663) (leaf 4555199))) (.fork (.fork (leaf 106115691389089) (leaf 106115557171361)) (.fork (leaf 106115288670369) (leaf 1109271653573446052925511303232))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4489665)) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 114912724066501)) (.fork (leaf 119311307448517) (leaf 121510330736837))) (.fork (.fork (leaf 4473285) (leaf 118211393167559)) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 114912858284231) (leaf 114912455614661))) (.fork (.fork (leaf 110514274869385) (leaf 119310502109321)) (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (.fork (leaf 129207314784459) (leaf 1134023806189564056888371396682)) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4440523) (leaf 4489675)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 109, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506059) (leaf 4587979)) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 122609439695047)) (.fork (leaf 122609439694991) (leaf 122609439662223))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025113807) (leaf 4407759)) (.fork (leaf 4489679) (leaf 4506063))) (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (leaf 114912724066449))) (.fork (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4473299) (leaf 4587987)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 121510330671253) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 4522453)) (.fork (leaf 135804116164695) (leaf 135804653068487)))) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 136905775325399)) (.fork (leaf 4473303) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136903762043081) (leaf 123709622493385))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 123, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136904298930377) (leaf 122610379350171))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245001371) (leaf 138003676356763)))) (.fork (.fork (.fork (leaf 120410684874907) (leaf 138003407790235)) (.fork (leaf 123709890978005) (leaf 123709890977997))) (.fork (.fork (leaf 139103322218715) (leaf 121510733455565)) (.fork (leaf 139103053766869) (.fork (leaf 139103053766861) (leaf 123709890928845)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 1178586625400023222798062420060)) (.fork (leaf 141304224555229) (leaf 4424157))) (.fork (.fork (leaf 123710025195735) (leaf 123710025195727)) (.fork (leaf 123710025162959) (leaf 123710025162911))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 1183547452611514839355532492894) (leaf 4456927))) (.fork (.fork (leaf 4489695) (leaf 123710025212065)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549))) (.fork (.fork (leaf 4473317) (leaf 4588005)) (.fork (leaf 135805726941411) (leaf 135805190037703))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1203352075904991068102371623014) (leaf 4506087))) (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 138004750229731) (leaf 131407411962059)))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 139104127639725)) (.fork (leaf 130307900154029) (leaf 139104127590573))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534459014884902752075886)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 115 [116, 119, 123, 99, 83, 51] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4506095)) (.fork (leaf 4530727) (leaf 135806129692899))) (.fork (.fork (leaf 138005287166179) (leaf 135805995344051)) (.fork (leaf 139104933028083) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 141304224751861)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775440087)) (.fork (leaf 1242968575345848894931856703606) (leaf 4456951))) (.fork (.fork (leaf 4473335) (leaf 136905775554745)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163835))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725))) (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4432411) (leaf 141304224751841))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1892455) (leaf 1908841))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 1957999)) (.fork (leaf 1974385) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 98416021889041) (leaf 99515533533201))) (.fork (.fork (leaf 137998441078801) (leaf 98418035154991)) (.fork (leaf 117109733105711) (.fork (leaf 138000454344751) (leaf 9663807499)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 7 24 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 24 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 22 41 (by decide)),⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 11677319179)) (.fork (leaf 12080734260) (leaf 12885426187))) (.fork (.fork (leaf 14227767307) (leaf 14362435670)) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 136349106503696))) (.fork (.fork (leaf 139647641436176) (leaf 17046855806)) (.fork (leaf 123155503644696) (leaf 136349643374616))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 41 0 (by decide)),(jointC h 4 1 42 0 (by decide))⟩,⟨(jointC h 4 0 59 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 4 0 62 0 (by decide))⟩,⟨(jointC h 4 1 62 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 62 0 (by decide)),(jointC h 8 1 62 0 (by decide))⟩,⟨(jointC h 11 0 47 0 (by decide)),(jointC h 11 0 59 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139648178307096) (leaf 11677319203)) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (.fork (leaf 12885426211) (leaf 14227767331)) (.fork (leaf 14228414548) (leaf 16643981347)))) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (.fork (leaf 98967723868206) (leaf 11677491246)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 136351119769646)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 62 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩,⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 16 0 62 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 12080144436) (leaf 109963242962996))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (leaf 136351522422836)))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 116561118134336) (leaf 123158187999296))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (.fork (leaf 14227767363) (leaf 16643981379)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 61 0 (by decide)),(jointC h 22 0 62 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 25 0 61 0 (by decide)),(jointC h 25 0 62 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩,⟨(jointC h 31 0 62 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 17046683715) (leaf 17047249022)) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (.fork (leaf 136352864600136) (leaf 138551887888456)) (.fork (leaf 139651399532616) (leaf 139651667968076)))) (.fork (.fork (.fork (leaf 116562057658446) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 139651802185806))) (.fork (.fork (leaf 136353669906516) (leaf 139652204838996)) (.fork (leaf 136353804124246) (.fork (leaf 139652339056726) (leaf 139653010145376)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 62 0 (by decide)),(jointC h 32 1 62 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩,⟨(jointC h 35 0 62 0 (by decide)),(jointC h 37 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),(jointC h 38 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 62 0 (by decide))⟩,⟨(jointC h 42 0 59 0 (by decide)),⟨(jointC h 42 0 62 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138555109113976) (leaf 139654620758136)) (.fork (leaf 139654889193596) (leaf 2236427))) (.fork (.fork (leaf 2301963) (leaf 2302091)) (.fork (leaf 2433035) (leaf 2482187)))) (.fork (.fork (.fork (leaf 2727947) (leaf 2891787)) (.fork (leaf 3022859) (leaf 3022987))) (.fork (.fork (leaf 3121163) (leaf 3285131)) (.fork (leaf 3530891) (leaf 3580043))))) :=
  ⟨⟨⟨⟨(jointC h 59 0 61 0 (by decide)),(jointC h 59 0 62 0 (by decide))⟩,⟨(jointC h 61 0 62 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 1 11 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3743883) (leaf 3793035)) (.fork (leaf 3940491) (leaf 4137099))) (.fork (.fork (leaf 4169867) (leaf 18858770448)) (.fork (leaf 19932512272) (leaf 32280543248)))) (.fork (.fork (.fork (leaf 2236451) (leaf 2301987)) (.fork (leaf 2433059) (leaf 2482211))) (.fork (.fork (leaf 2547747) (leaf 2727971)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3023011)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩,⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 0 11 0 (by decide))⟩,⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 26 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩,⟨(endpointC h 16 0 47 0 (by decide)),⟨(endpointC h 16 0 55 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121187) (leaf 3514531)) (.fork (leaf 3530915) (leaf 3580067))) (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 4137123) (leaf 4169891)))) (.fork (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 19932758062) (leaf 20738064430))) (.fork (.fork (leaf 22482894894) (leaf 30670176302)) (.fork (leaf 32280789038) (leaf 33891401774))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩,⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 7 0 (by decide)),(endpointC h 22 0 11 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),(endpointC h 22 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 38 0 (by decide)),(endpointC h 22 0 35 1 (by decide))⟩,⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 18859065396) (leaf 19932807220))) (.fork (.fork (leaf 22482944052) (leaf 28925394996)) (.fork (leaf 30670225460) (leaf 31072878644)))) (.fork (.fork (.fork (leaf 32280838196) (leaf 34159886388)) (.fork (leaf 23691001920) (leaf 32280936512))) (.fork (.fork (leaf 2236483) (leaf 2302019)) (.fork (leaf 2302147) (.fork (leaf 2433091) (leaf 2482243)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 11 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩,⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩,⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 1 11 0 (by decide)),⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531395) (leaf 2728003)) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3743939) (leaf 3776707)))) (.fork (.fork (.fork (leaf 3940547) (leaf 4137155)) (.fork (leaf 4169923) (leaf 18859229256))) (.fork (.fork (leaf 20738277448) (leaf 28925558856)) (.fork (leaf 32281002056) (leaf 33891614792))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 1 25 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩,⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 35 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩,⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34160050248) (leaf 19933020238)) (.fork (leaf 20738326606) (leaf 18322456660))) (.fork (.fork (leaf 19933069396) (leaf 20201504852)) (.fork (leaf 20738375764) (leaf 24764907604)))) (.fork (.fork (.fork (leaf 28925657172) (leaf 24764923990)) (.fork (leaf 18322751608) (leaf 18859622520))) (.fork (.fork (leaf 19933364344) (leaf 20738670712)) (.fork (leaf 22483501176) (.fork (leaf 26912686200) (leaf 28791734392)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 38 0 19 0 (by decide))⟩,⟨(endpointC h 38 0 25 0 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 21 0 (by decide))⟩,⟨(endpointC h 41 0 25 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 22 1 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 59 0 7 0 (by decide)),(endpointC h 59 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 19 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩,⟨(endpointC h 59 0 38 0 (by decide)),⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925952120) (leaf 30670782584)) (.fork (leaf 32281395320) (leaf 34160443512))) (.fork (.fork (leaf 26912718972) (leaf 17517494398)) (.fork (leaf 18322800766) (leaf 18859671678)))) (.fork (.fork (.fork (leaf 19128107134) (leaf 19933413502)) (.fork (leaf 20336066686) (leaf 20738719870))) (.fork (.fork (leaf 20872937598) (leaf 21544026238)) (.fork (leaf 22349332606) (.fork (leaf 22483550334) (leaf 22886203518)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 22 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩,⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 7 1 (by decide)),(endpointC h 62 0 1 0 (by decide))⟩,⟨(endpointC h 62 0 7 0 (by decide)),(endpointC h 62 0 11 0 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 13 0 (by decide)),(endpointC h 62 0 19 0 (by decide))⟩,⟨(endpointC h 62 0 22 0 (by decide)),(endpointC h 62 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 26 0 (by decide)),(endpointC h 62 0 31 0 (by decide))⟩,⟨(endpointC h 62 0 37 0 (by decide)),⟨(endpointC h 62 0 38 0 (by decide)),(endpointC h 62 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23020421246) (leaf 23691509886)) (.fork (leaf 24765251710) (leaf 25570558078))) (.fork (.fork (leaf 26912735358) (leaf 28926001278)) (.fork (leaf 29328654462) (leaf 30133960830)))) (.fork (.fork (.fork (leaf 30670831742) (leaf 30939267198)) (.fork (leaf 31073484926) (leaf 31476138110))) (.fork (.fork (leaf 31610355838) (leaf 32281444478)) (.fork (leaf 32549879934) (.fork (leaf 33892057214) (leaf 34160492670)))))) :=
  ⟨⟨⟨⟨(endpointC h 62 0 42 0 (by decide)),(endpointC h 62 0 47 0 (by decide))⟩,⟨(endpointC h 62 0 55 0 (by decide)),(endpointC h 62 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 7 1 (by decide)),(endpointC h 62 0 22 1 (by decide))⟩,⟨(endpointC h 62 0 25 1 (by decide)),(endpointC h 62 0 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 35 1 (by decide)),(endpointC h 62 0 37 1 (by decide))⟩,⟨(endpointC h 62 0 38 1 (by decide)),(endpointC h 62 0 41 1 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 42 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩,⟨(endpointC h 62 0 49 1 (by decide)),⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018749857795) (leaf 72018749874179)) (.fork (leaf 638797008801739530532833755139) (leaf 4210947))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4309251)))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4374787) (leaf 4399639))) (.fork (.fork (leaf 11545476112387) (leaf 37933755179011)) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))))) (.fork (.fork (.fork (.fork (leaf 4243717) (leaf 4342021)) (.fork (leaf 8246941245443) (leaf 12645390409731))) (.fork (.fork (leaf 21441483431939) (leaf 648721082183211673325238550535)) (.fork (leaf 4210951) (leaf 13745036271623)))) (.fork (.fork (.fork (leaf 22541129293831) (leaf 22541666164743)) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (.fork (leaf 22541666164741) (leaf 22541666230281)) (.fork (leaf 18143619719177) (.fork (leaf 14844279480323) (leaf 14844413698051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (leaf 24740957921293))) (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 25839664226311)))) (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 43433863536647) (leaf 668530540958600925356459376646)) (.fork (leaf 44535522664463) (leaf 61028197326863))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 79715733987337)) (.fork (leaf 79716807745551) (leaf 673482905652448238364382035976))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)))) (.fork (.fork (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888)) (.fork (leaf 4227345) (leaf 4260113))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908))) (.fork (.fork (leaf 48933971894293) (leaf 64327134912533)) (.fork (leaf 4325653) (leaf 30238650343447)))) (.fork (.fork (.fork (leaf 30238247673863) (leaf 47832447000599)) (.fork (leaf 31339772583959) (leaf 48934106112023))) (.fork (.fork (leaf 18143619768329) (leaf 48929945346057)) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568))))) (.fork (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (leaf 85214231765019))) (.fork (.fork (leaf 85214097530891) (leaf 85218258296859)) (.fork (leaf 85214231748619) (.fork (leaf 85216110796811) (leaf 85218258280459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4342043) (leaf 51129505521691)) (.fork (leaf 703197093815532109814848192524) (leaf 4325661)))) (.fork (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 17044242358287) (leaf 708149458509379421723259224078))) (.fork (.fork (leaf 4260127) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 53328528793625))))) (.fork (.fork (.fork (.fork (leaf 53328528793617) (leaf 18143888220177)) (.fork (leaf 35736342732825) (leaf 53328528777241))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53328528744465)))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 70925010083873) (leaf 54428308889603))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 29140078370853) (leaf 24741763391493))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 29140078338053)) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (.fork (leaf 30239321546759) (leaf 34638307647527)) (.fork (leaf 57727112241161) (leaf 732911280207620468745741565960)))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4358441) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4358443) (leaf 95111044505643))))) (.fork (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95115071037483))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (leaf 95115071168557))) (.fork (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)) (.fork (leaf 4227373) (.fork (leaf 4358445) (leaf 61027123585067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 96214717030447) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))) (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 4358447)))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 62125695672361) (leaf 35737416605713))))) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62125695672337)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 63225878470707) (leaf 757673105447744465411428859922)) (.fork (leaf 31339772813363) (leaf 4358451)))) (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239992635415) (leaf 767577834835439091427274178582)) (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886))) (.fork (.fork (leaf 767577834835439091427274276902) (leaf 767577832769376733023948816406)) (.fork (leaf 35738356228151) (leaf 35737953558581)))) (.fork (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (.fork (leaf 31339772715033) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 31339638497305))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 34638576050203)) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (leaf 35738221977645)))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 34638576148527))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34638307647519) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4399639)))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 802244386511778662864833232900) (leaf 802244386511814693861076803650)))))) (.fork (.fork (.fork (.fork (leaf 51132995575877) (leaf 4227397)) (.fork (leaf 4243781) (leaf 4342085))) (.fork (.fork (leaf 4391237) (leaf 807196751205662003570263212038)) (.fork (leaf 52232641437767) (leaf 4391239)))) (.fork (.fork (.fork (leaf 50033081294923) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))) (.fork (.fork (leaf 4211019) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (.fork (leaf 61029271330891) (leaf 61028197556239)) (.fork (leaf 827006209981051255601953849358) (leaf 827006209980988204657079271438))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 53331750412365) (leaf 62127843434573))))) (.fork (.fork (.fork (.fork (leaf 44535523155985) (leaf 62128917192783)) (.fork (leaf 62127843434513) (leaf 62128917192781))) (.fork (.fork (leaf 53331750395921) (leaf 62127843418129)) (.fork (leaf 62128917192721) (leaf 836910939368709853920291733522)))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4391251)) (.fork (leaf 51132995624981) (leaf 841863304062557166928214392852))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 68727329235029)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815668756377456688769843222) (leaf 53332690018391))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287348821) (leaf 48934106603545)) (.fork (leaf 53332287348761) (leaf 53332287332377))) (.fork (.fork (leaf 67626206978075) (leaf 52232909905947)) (.fork (leaf 52232909840411) (leaf 67626341195803)))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555817045)) (.fork (leaf 53332555817037) (leaf 68725987057755))) (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 53332555767885) (leaf 68725987057749))))) (.fork (.fork (.fork (.fork (leaf 53332555767837) (leaf 68725987057741)) (.fork (leaf 53332555702301) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 861672762837928402911926845468)) (.fork (leaf 4227421) (leaf 53332690034767)))) (.fork (.fork (.fork (leaf 53332690001999) (leaf 53332689936415)) (.fork (leaf 52232641437727) (leaf 871577492225609515379708264480))) (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (.fork (leaf 871577491081897872010833952800) (leaf 871577492225609516479488393296)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4342113) (leaf 4366867))) (.fork (.fork (leaf 4391265) (leaf 124801751228515)) (.fork (leaf 124802288148579) (leaf 876496006111077417330701516834)))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347))) (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 57731139264581) (leaf 61029942616163))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227497)) (.fork (leaf 66528037642281) (leaf 67627415068771))) (.fork (.fork (leaf 61030076801099) (leaf 67627146567755)) (.fork (leaf 62129722712109) (leaf 59930564993069)))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (.fork (leaf 62129856929871) (leaf 62129856929839)) (.fork (leaf 62129856700463) (.fork (leaf 906244044492244896076461097006) (leaf 4260207))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309359) (leaf 70926084202601)) (.fork (leaf 62129856913489) (leaf 70926084153425))) (.fork (.fork (leaf 911196409186092210184163819568) (leaf 4227441)) (.fork (leaf 4334095) (leaf 4358513)))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555347) (leaf 65428660183091))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148440629) (leaf 68727329300565))))) (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 64328208916533) (leaf 921101138131064978430174593076))) (.fork (.fork (leaf 4325749) (leaf 65428660084791)) (.fork (leaf 926053502972490749277473914966) (leaf 4358519)))) (.fork (.fork (.fork (leaf 4301323) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 137997098901619))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137996964618299) (leaf 137996964552763)) (.fork (leaf 940910596906454227163330347068) (leaf 4227453))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4358525) (leaf 4391293)))) (.fork (.fork (.fork (leaf 4235779) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926084087873) (leaf 950815326183454880137596371008)) (.fork (leaf 4391297) (leaf 89619124215811))))) (.fork (.fork (.fork (.fork (leaf 89619258433539) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4473219)) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 960700713901814876047806603268) (leaf 4505989))) (.fork (.fork (leaf 4538757) (leaf 78624276406403)) (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109412615250051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110510650499207) (leaf 110510650499205)) (.fork (leaf 970595771292620742025836265480) (leaf 114912455172233))) (.fork (.fork (leaf 4505993) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 111610833232003)))) (.fork (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (leaf 131405532487823))) (.fork (.fork (leaf 4456847) (leaf 4505999)) (.fork (leaf 88520417992841) (leaf 79724190703633)))) (.fork (.fork (.fork (leaf 114909770817679) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4506001)) (.fork (leaf 4571537) (leaf 117108525670533))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 1000319631452539333066965942292) (leaf 1000319630567095617528907464724)))) (.fork (.fork (.fork (leaf 134704470073493) (leaf 4424085)) (.fork (leaf 4473237) (leaf 4522389))) (.fork (.fork (leaf 120409073868827) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4571547))) (.fork (.fork (leaf 88521223397525) (leaf 121506840682651)) (.fork (leaf 121506572230805) (leaf 1020129090227928585098253926428)))) (.fork (.fork (.fork (leaf 4489629) (leaf 4571549)) (.fork (leaf 105014166282395) (leaf 105014032031887))) (.fork (.fork (leaf 122608365592731) (leaf 106113677910161)) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 106113677893777))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123705863938193) (leaf 123708011454621)) (.fork (leaf 123708011454609) (leaf 141302345244833))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (leaf 1044890913106860332580175134758))) (.fork (.fork (leaf 4456871) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093)))))) (.fork (.fork (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (leaf 103915728511021))) (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (leaf 95118829920301)))) (.fork (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (leaf 1059748007188411278803332268172))) (.fork (.fork (leaf 4506029) (leaf 105015105904783)) (.fork (leaf 131404458745999) (.fork (leaf 105015105675311) (leaf 1064700371882245078263190896686))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686))) (.fork (.fork (leaf 1064685864255900868649226977326) (leaf 4456879)) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (.fork (leaf 4555183) (leaf 4571567)) (.fork (leaf 106114751783085) (leaf 97318524526737))) (.fork (.fork (leaf 106114751766673) (leaf 1074605100974805312646807699506)) (.fork (leaf 4473267) (leaf 134702591025317))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))) (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 136905640845493) (leaf 4424117)))) (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 136902151184565) (leaf 1089445269836591205483652775992))) (.fork (.fork (leaf 141303955857593) (leaf 4456889)) (.fork (leaf 4473273) (.fork (leaf 138001528610971) (leaf 138001260109979))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 106115557187757)) (.fork (leaf 139100906021037) (leaf 106115557138605))) (.fork (.fork (leaf 139101174472877) (leaf 139100905971885)) (.fork (leaf 139100905906333) (leaf 106115691405487)))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)) (.fork (leaf 4489663) (leaf 4555199))) (.fork (.fork (leaf 106115691389089) (leaf 106115557171361)) (.fork (leaf 106115288670369) (leaf 1109271653573446052925511303232))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))) (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4489665)) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 114912724066501)) (.fork (leaf 119311307448517) (leaf 121510330736837))) (.fork (.fork (leaf 4473285) (leaf 118211393167559)) (.fork (leaf 127007486189767) (leaf 113812943986823)))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 114912858284231) (leaf 114912455614661))) (.fork (.fork (leaf 110514274869385) (leaf 119310502109321)) (.fork (leaf 128106595131529) (leaf 1129071441495734758279226654792))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 136904835801289)) (.fork (leaf 4424137) (leaf 4473289)))) (.fork (.fork (.fork (leaf 4506057) (leaf 4587977)) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (.fork (leaf 129207314784459) (leaf 1134023806189564056888371396682)) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 4440523) (leaf 4489675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506059) (leaf 4587979)) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 122609439695047)) (.fork (leaf 122609439694991) (leaf 122609439662223))) (.fork (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))))) (.fork (.fork (.fork (.fork (leaf 123710025113807) (leaf 4407759)) (.fork (leaf 4489679) (leaf 4506063))) (.fork (.fork (leaf 114912858317001) (leaf 123709085573325)) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 123709085573265)) (.fork (leaf 123709085556937) (leaf 114912724066449))) (.fork (.fork (leaf 123709085524113) (leaf 1153833264669805403740172337234)) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4473299) (leaf 4587987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330671253) (leaf 1158785629363652716748094996564)) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))) (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 4522453)) (.fork (leaf 135804116164695) (leaf 135804653068487)))) (.fork (.fork (.fork (leaf 1163730740281207899548793618518) (leaf 136905775325399)) (.fork (leaf 4473303) (leaf 119311441764553))) (.fork (.fork (leaf 136903762043093) (leaf 123709622509769)) (.fork (leaf 136903762043081) (leaf 123709622493385))))) (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136904298930377) (leaf 122610379350171))) (.fork (.fork (leaf 121510733373595) (leaf 138003542139035)) (.fork (leaf 122610245001371) (leaf 138003676356763)))) (.fork (.fork (.fork (leaf 120410684874907) (leaf 138003407790235)) (.fork (leaf 123709890978005) (leaf 123709890977997))) (.fork (.fork (leaf 139103322218715) (leaf 121510733455565)) (.fork (leaf 139103053766869) (.fork (leaf 139103053766861) (leaf 123709890928845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (.fork (leaf 139103053652125) (leaf 1178586625400023222798062420060)) (.fork (leaf 141304224555229) (leaf 4424157))) (.fork (.fork (leaf 123710025195735) (leaf 123710025195727)) (.fork (leaf 123710025162959) (leaf 123710025162911))))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 1183547452611514839355532492894) (leaf 4456927))) (.fork (.fork (leaf 4489695) (leaf 123710025212065)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))) (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (leaf 4555235)))) (.fork (.fork (.fork (leaf 4588003) (leaf 128108474425541)) (.fork (leaf 1198399711211152762293703704676) (leaf 4440549))) (.fork (.fork (leaf 4473317) (leaf 4588005)) (.fork (leaf 135805726941411) (leaf 135805190037703))))) (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1203352075904991068102371623014) (leaf 4506087))) (.fork (.fork (leaf 136904835915977) (leaf 136904835899593)) (.fork (leaf 138004750229731) (leaf 131407411962059)))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 139104127639725)) (.fork (leaf 130307900154029) (leaf 139104127590573))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 1223161534459014884902752075886))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4506095)) (.fork (leaf 4530727) (leaf 135806129692899))) (.fork (.fork (leaf 138005287166179) (leaf 135805995344051)) (.fork (leaf 139104933028083) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104933028069)) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664330421) (leaf 141304224751861)))))) (.fork (.fork (.fork (.fork (leaf 136905775538391) (leaf 136905775440087)) (.fork (leaf 1242968575345848894931856703606) (leaf 4456951))) (.fork (.fork (leaf 4473335) (leaf 136905775554745)) (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)))) (.fork (.fork (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584)) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 139105067229307)) (.fork (leaf 139105067163867) (leaf 139105067163835))) (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (leaf 1257824460501553204927940493436)))) (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4465183) (leaf 4489725))) (.fork (.fork (leaf 4522493) (leaf 4555261)) (.fork (leaf 4432411) (leaf 141304224751841))))) (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (leaf 1089541))) (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (leaf 1171471)))) (.fork (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (leaf 1302559))) (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1515577) (leaf 1564735)) (.fork (leaf 1581121) (leaf 1613893))) (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823)))) (.fork (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (leaf 1826911))) (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1892455) (leaf 1908841))))) (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 1957999)) (.fork (leaf 1974385) (leaf 1990771))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (leaf 2072701)))) (.fork (.fork (.fork (leaf 2105473) (leaf 96216998600721)) (.fork (leaf 98416021889041) (leaf 99515533533201))) (.fork (.fork (leaf 137998441078801) (leaf 98418035154991)) (.fork (leaf 117109733105711) (.fork (leaf 138000454344751) (leaf 9663807499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 11677319179)) (.fork (leaf 12080734260) (leaf 12885426187))) (.fork (.fork (leaf 14227767307) (leaf 14362435670)) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 136349106503696))) (.fork (.fork (leaf 139647641436176) (leaf 17046855806)) (.fork (leaf 123155503644696) (leaf 136349643374616))))) (.fork (.fork (.fork (.fork (leaf 139648178307096) (leaf 11677319203)) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (.fork (leaf 12885426211) (leaf 14227767331)) (.fork (leaf 14228414548) (leaf 16643981347)))) (.fork (.fork (.fork (leaf 16644333688) (leaf 16912769148)) (.fork (leaf 17046683683) (leaf 17046986878))) (.fork (.fork (leaf 98967723868206) (leaf 11677491246)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 136351119769646))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 12080144436) (leaf 109963242962996))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (leaf 136351522422836)))) (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 116561118134336) (leaf 123158187999296))) (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (.fork (leaf 14227767363) (leaf 16643981379)))))) (.fork (.fork (.fork (.fork (leaf 17046683715) (leaf 17047249022)) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (.fork (leaf 136352864600136) (leaf 138551887888456)) (.fork (leaf 139651399532616) (leaf 139651667968076)))) (.fork (.fork (.fork (leaf 116562057658446) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 139651802185806))) (.fork (.fork (leaf 136353669906516) (leaf 139652204838996)) (.fork (leaf 136353804124246) (.fork (leaf 139652339056726) (leaf 139653010145376))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138555109113976) (leaf 139654620758136)) (.fork (leaf 139654889193596) (leaf 2236427))) (.fork (.fork (leaf 2301963) (leaf 2302091)) (.fork (leaf 2433035) (leaf 2482187)))) (.fork (.fork (.fork (leaf 2727947) (leaf 2891787)) (.fork (leaf 3022859) (leaf 3022987))) (.fork (.fork (leaf 3121163) (leaf 3285131)) (.fork (leaf 3530891) (leaf 3580043))))) (.fork (.fork (.fork (.fork (leaf 3743883) (leaf 3793035)) (.fork (leaf 3940491) (leaf 4137099))) (.fork (.fork (leaf 4169867) (leaf 18858770448)) (.fork (leaf 19932512272) (leaf 32280543248)))) (.fork (.fork (.fork (leaf 2236451) (leaf 2301987)) (.fork (leaf 2433059) (leaf 2482211))) (.fork (.fork (leaf 2547747) (leaf 2727971)) (.fork (leaf 2891811) (.fork (leaf 3022883) (leaf 3023011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3121187) (leaf 3514531)) (.fork (leaf 3530915) (leaf 3580067))) (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 4137123) (leaf 4169891)))) (.fork (.fork (.fork (leaf 18322145326) (leaf 18859016238)) (.fork (leaf 19932758062) (leaf 20738064430))) (.fork (.fork (leaf 22482894894) (leaf 30670176302)) (.fork (leaf 32280789038) (leaf 33891401774))))) (.fork (.fork (.fork (.fork (leaf 34159837230) (leaf 18322194484)) (.fork (leaf 18859065396) (leaf 19932807220))) (.fork (.fork (leaf 22482944052) (leaf 28925394996)) (.fork (leaf 30670225460) (leaf 31072878644)))) (.fork (.fork (.fork (leaf 32280838196) (leaf 34159886388)) (.fork (leaf 23691001920) (leaf 32280936512))) (.fork (.fork (leaf 2236483) (leaf 2302019)) (.fork (leaf 2302147) (.fork (leaf 2433091) (leaf 2482243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2531395) (leaf 2728003)) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3530947) (leaf 3580099)) (.fork (leaf 3743939) (leaf 3776707)))) (.fork (.fork (.fork (leaf 3940547) (leaf 4137155)) (.fork (leaf 4169923) (leaf 18859229256))) (.fork (.fork (leaf 20738277448) (leaf 28925558856)) (.fork (leaf 32281002056) (leaf 33891614792))))) (.fork (.fork (.fork (.fork (leaf 34160050248) (leaf 19933020238)) (.fork (leaf 20738326606) (leaf 18322456660))) (.fork (.fork (leaf 19933069396) (leaf 20201504852)) (.fork (leaf 20738375764) (leaf 24764907604)))) (.fork (.fork (.fork (leaf 28925657172) (leaf 24764923990)) (.fork (leaf 18322751608) (leaf 18859622520))) (.fork (.fork (leaf 19933364344) (leaf 20738670712)) (.fork (leaf 22483501176) (.fork (leaf 26912686200) (leaf 28791734392))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28925952120) (leaf 30670782584)) (.fork (leaf 32281395320) (leaf 34160443512))) (.fork (.fork (leaf 26912718972) (leaf 17517494398)) (.fork (leaf 18322800766) (leaf 18859671678)))) (.fork (.fork (.fork (leaf 19128107134) (leaf 19933413502)) (.fork (leaf 20336066686) (leaf 20738719870))) (.fork (.fork (leaf 20872937598) (leaf 21544026238)) (.fork (leaf 22349332606) (.fork (leaf 22483550334) (leaf 22886203518)))))) (.fork (.fork (.fork (.fork (leaf 23020421246) (leaf 23691509886)) (.fork (leaf 24765251710) (leaf 25570558078))) (.fork (.fork (leaf 26912735358) (leaf 28926001278)) (.fork (leaf 29328654462) (leaf 30133960830)))) (.fork (.fork (.fork (leaf 30670831742) (leaf 30939267198)) (.fork (leaf 31073484926) (leaf 31476138110))) (.fork (.fork (leaf 31610355838) (leaf 32281444478)) (.fork (leaf 32549879934) (.fork (leaf 33892057214) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,186104251986542214890497141950568992775,204715715923834479875035254791665913869,1677031148742581712167152302959373020729361,2795589178279578608743152335584827031729545696354209435669,38944762041267400733681391961640984,42512821916204311943080085215842329,180786690887057399296261342489443831835,3763488851832612090560235606049,180786690887057399296261375476134842403,32886730854116157514563312765433374896712696565800,29856974738307891843248747082846252,1644360053834124851059899494347431228936240,38944762046103104174287087970193459,22717804196366732980586534314741815,22068687851214777970012097658523707,204715716399240931661029344854877540413,180781498580256658232740009300354928703,43567269502090665129625028923592769,186104251986542214742670987781759832131,4753999269073820604872522731589,180786691055414826934773596026428461126,22717804196366732980586532435136584,3169205089899514502266808701001,2439314167801031911181859215795346656301135,3644650234838908665822849798227,24989711405599679413259709092335703,147387617368,29856974738307892383682901658996827,139865002079,136650199137,3347527697054309484932488564835,262366567959297537872760932,2341300877964058310528334680027441021751402,3288099320137791868688260272235,3288099321908733349556975439980,3268289863133344097525284802669,2206991148294064896001969964121238533673771585601999573104,3169281252668872079474821173361,206045106109543777467506054760994902130,25962752021863400093065534578921589,3624840776063483376198047174777,1644360053834124851057981014944967000494202,186104252075675106644611919399380095100,265862232723678548598829126245079847040,3169205088866370713557492830340,265862476172014914599720371987679809669,26936109646286007343011323707789446,186104252075671479867369263687937560714,43162096766047774152942870219264139,24989711368122979023220606944546957,186104251986539797038821883895201075342,1677031141602618934544459755393754554142864,43242750948432238402841872903016596,61873980822817709363727590869100337615408095113630253840601238,29856945013239396743135804331036832,25962722349988821341376621411569830,265862395022569459364472591800288678058,2341300877963929563555027474510490168103083,4575694797429831507103958143150,289791500535351403257753963260164870320,760349891013496714025773096096321950924712764856275122,148459851955,760341120219373510069379499691123885335545539798700215,180786691213871151963536491380830638265,34888101785837554388561591848636602,38944762046103104066176506045403324,337644439194159096572332202881644892349,34887794776707811614253449079099583,41657524977320113908159717963498964063937754140868,3961659608259324773984574607559,42594189297145527381072347183255753,35374632025900666463176820036079819,32778889669979767106101143234613455,32778889669976225331238991000703184,4575714140242945341170752360657,1644360048722908113336188652890461175058642,29856974723800339286011030179057875,41945152189828673927506035142103252,3424329589804749168920475707445030308054542324329608958339328795054297,204715715923870748239973569215937515739,4555904682500627811459051950300,1137509385371621685994188157317080332076561649256304869,364893693692595524530553202105858855144,24502874109260193320881697697501418,24502874146735860711267074377715947,1644360053834124834132871930343378427252975,3486193907448872446047302979824,26936099741556029352577140663914743,180786690887057403723516010550748516604,362235237938739197499084771006273753342,42837340469862738669863241236418820,5268800961895575607762986799366,43486615319706200879726026239840520,364229079932416571308440481596694270221,366887535923986403054248095717254959374,45110475893359959425771834543509778,45434994447018386152554990564086035,138791981333,41944676733798531495709248820711702,41944914447302065171209562179834135,139867361560,139865526554,139865788699,42269195287456958222492404841287964,145238757661,359576781709455861038937973864737476894,359576781947169365753277156885713064223,146312368416,362235237701025692784745587985298166050,44218049870799285927118155486925091,42593713841115384949275560861864228,142011306277,142013206822,142014386471,42918232394773811676058716882440488,42918707850803954107855503203832105,143087669546,143085310251,143085048108,143086752046,143086948655,143087014192,43242988661935772078342186262139185,144159052082,147385389363,147386503476,147386044725,147385913654,147384340791,147385323832,147385520441,147386372410,147387552060,148457951549,148459786558,148458934591,148459983169,148461031746,148457689412,148457886021,367552149684165356276360816226419544391,44867086978116139380684467528077640,149534314825,370210605913448692736507613367955820875,150605435212,150606418253,372869061905018524482315227488516510032,42269848960903835281478738002481489,43243404621879115461828206064210258,168822665824880815809187060275447238995,41945350216704183943947613135671636,42837994143311386508185462827782485,168824612936231784131209582632728138070,42188976845453308407842385458303319,41863963074673623860926996015354200,43162037289307330768059620097659225,140906930386118109082739580691001250138,44866631331544772338139712624660827,45191149885203199064922868645237084,44461220852975272587126889360789853,45515906152365159449172146427662686,19148456740462739700920832449974623,44867027501375695995801217406472544,164843419934070030979772996301038031201,45435014256477161523720047385776482,44218069680258061298283212308615523,44542588233916488025066368329191780,168831753433968778648032147968334369125,44867126597033394993196376687579494,25963197756440607443559670334099815,2363089587490082194938755411020796789330280,26286993318058866233089087030530409,26936753373896771997326899487871338,37159692081219635016118158491750763,2537314159353602726922352380637617653879148,2537314159353602726922057232732438301053293,2931508511770125558515583160686,26936753365434291260024493385879919,2931520601028285667213412929904,37159692081219339868212979138924913,26936753373896771997326893313593714,3169281252668908119266956415347,3169281252668872081673844429172,4437086614293784211702045217141,4437010451524426632295009489270,4437086614293820249297304686967,3486193907448908483642562449784,30830500677841897104213320446415225,3763492480381300689683561189754,3486156430305742534773857849723,3486193907448908483642564022652,3486193907448908474844321943933,3486193907448908483640414966142,4417277155518394959670354579839,2674044787859293618926168248704,4753961791930654664802058637697,4753999269073784576075503767938,3941850147122770305940413682051,3307908778618033211142551572868,3307908780684086572792720855429,3704068939906147500674024935814,216680227991626147811965585191812043143,2733473164185317259833700913544,4991683760158784831759117455753,4991683760158820860556136419722,4357781079346364821934611108235,2931509719957967308410813944204,3347527697054273456135469601165,3684254645279851767947855532430,41216362200272439403626001102967183,5031297842006212819711761977744,3882383085170482968103345066385,4991675297235325671585865273746,4991683760158820886948710453651,4991683760158820886944415486356,4991683760158820886948711502229,4575694797429831507103957062038,4575714142308998702820923478423,215350837716757361802056456785755214232,215350837716757361801984392577199215001,3288099321908733349558586053018,3288099321908679299764377227675,4555904681762703998716461060509,4555904683533645479585176228254,4753999269073820613670764810655,4753999269073820613670763237792,4575714142308998702819847901601,4753999269073820613668615754146,3803107770711970567276613079459,4971874301383395579727426818468,3446574990340905884941785371045,4892646137836059539611008307622,4714346501600092891192249684391,4734189810446059357422129975720,4734189810298395324043813130665,4437086614293820240499064181162,4437086614293820249297305211307,4437086614293820249295157203372,3169281252668908119269104423341,3307908780684086572792722690478,4555904683533591429792578015663,4555904683533645479586786841008,4476666848432160529054062219698,41216362206317068411627154429088180,24014927634359034497631122274652597,25962603507745050016945417319616950,26936159182022499016046890506031543,29856974723800339592255804840251832,4555904684271605314527447880121,41216391921713714539212265485668794,26936278003712760627722096963097019,40891843652658051479112226904379836,40891873368057206489992163032306109,40891873368057206489992155247579582,760336735714396183146176058533612754111600567121285567,760346967296467520820031565527300628196470016733811137,26936753373896771997313703469289923,303082807254490927556011996220332708292,38944771949623418457329287430148549,265862394982955378107340423002442961350,265862476172014914599450145013847560647,220660853759855111717377115745044271560,37321971167508361692587715123876298,34238985495089327314007140776120780,203386082170886125924148074849304646094,26936753373896771997313699174060496,30830976061325863755319075576910290,2983764622806425916698300376969265524183508,265862395022569459364706811967606886871,28558900489820572638091760171454936,303082807244587407241764982834264805850,37321812696675042520708286523019740,36997413005813602061590891610771934,30830530399283615249872336041447904,37484250257423127868046414793085409,37321812696675042628810070742700515,3479275619725248328983523385117586881175982565,305741587804218826545941785975734964711,38944762012252443301271329315492329,2983764625483951557878559356415707923288554,1341079759840499971006083916684386130050996685400183275,24442999813296436505318398341138542799347356140,25962752094399687247816819930993133,2989209139297966947522438753201266093920750,34887626399937359663845067264856559,760345506196178255317212481390793485834942721522864625,3054543353746787132507406677828165590520307,37484091789007808107531414598554100,25962752094399687139712835882324469,26773880095735248403402004212552182,40891873363221060489695665292317175,372204367015233805325378681560091398649,38944762046106646003185838929744378,40891873368057206742228927343399419,5620408538847735341439116704470729969573630461,2068999877609126981555367684919829447741950,28558900489821605871950275091108351]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 27146059431290725399331004203961174615419868609786893178907909520936348173385878951923781662930343647113759866848243029025943424412673384449970093198476528139265988644399930117071772076199872909654137313867759540793489057087841384837726539273355963569144814665591993779305901277309460523181277686277978274003305268553002684044180506651903739884535681513425542008059992697740458152900287551439350859449613532942122825582053569466693597987253407438258192030202023508420902496622921848571797181713318443750990956985705792113137374581297000809199629611387791710013817078972329436910532379756311010181864919285402478940090907844246216486407005222727673509553236601818239853420135420301310710431841938287725992016100655180575664978680393978245851050688631027473298285240704737775537722646159505650729428134336358174504100096141352555060498421222274752519775618482574422544533355118270440407909590092169990694411428568283762156770441218852751356547327199911918436735230679065122465823183442462602011596042102966504097677082852783865842164038534822342546412526029544016794912183728453461507584700107575386773608644323100250418600393655754169149392360562288778910032173078197943281825750287139411102971657375970726964706807516574229047135709491626340474005499706025887362976641408069965015448373872529414270669472810539881535313388791166294352198751678747744537778393053368691599422214687960579985549370144434773957288268112556403377375699956904353463854372514370368358802861422602708713523307417734550791480248328860401675999350598081153176377225901127514417269553465691617381463594797162396239242003280076610319073473334905770923159745784030515916725911794567125176077891400743226159163415755134355516823630542322237451832495744191431024068942711380177937718503664583253133400725880582685859349318213910365621034141392025389356722457552408469461036719170128394357923072892749697284832390980808772014581608911962546485948244141533266457524083481587345751532105020227267685411562396489956815780626421840972876562793316728875297567592757813590886542481919372087455870962552716890838385821604757281301928713467348961819518854974895004541189032122201807944649178871744586430453283993270580407655169186285651432210376941857978065469639064014847936936007390046438702989650649418818586399203359583948819215783526801078446011099601563662529401484608838561398035413422470803729524642034709316987328730473929269669231182377194385035741975483465659382910096125624328078970392219683014491120326677499843399760888428282979959960023053704864832782244898073181881094545032373133453797767424389715086683757673748750505979115139633113078008723283098122803826201085242313350791941624033445039538390673636990440613348563473262136429424492431991696687898526963273299593971575508946639939388082157117003286047845659219015024633499716811466847908902597689016420298500199485365395030724408779547419338887660773272369795857169702440713094261938625316330462571258742583416439386173515641015794255754612129581462103143001807370236542514459198962981093869172094283574190962012626539200990653783169165859344762294963464577821440614826825373928840161568727769147971651795770190724836321384194197699803079014066120769023472516268436622239538147923058968221469511676852986334574717524359412599742609710117388588864256418501092991024677005988315316274869832005823737434228611513056157343470640259291129525853501004543487368868952027082520430810898698376610994492454772342664629727972043948583894684932083872444993223791884893159016591215257288980504813072767202027070770604631646888373181362774281509501895423111002752216741075565300650417429424290149011441958471873877689976730600270579539319560500088637334390309202659920417383302729581715696712243775025226150923061514647445956431074590643695182959261302853388273411553265790168680120724979387484471902498669792036048534334923726795319552293532323776075533373645639994565311919903826206058004229403820572557023975274535710171967290379970026038216886430506200939839348391975427896663543891358718978468675316093872841442942945121846218897992191349340804480292532832295949114453868743115490707970175215266354127798295572200341922551522593454299775789260724086216500280509308661036996383373126571030632302342998995496887681308140128669174103783058631166113317586609103075391386430970833171805095194265161792474027004793063168946489969914329754280176515679286)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3486193907448872443848279724544,40891873368057206489985562741314049,26286993318060046824709804441833988,204715715834672574343773432228915319301,41216362206317068501699146976498182,6228714459395092602411700974197540601986305048678605197831,204715715923870747649659740058528387597,174443973988401363246565036099699655027577094983116954663274222094,36997412994932088985341109347815952,40891873368057206489992157663498769,3288099320875715681430851162644,43486476661956663344217073532375573,41216391921715633288841700593537559,37322139533397595678552304642298394,28558900523671823897003079251268125,3005542694857550762757587873009091034944031,303084186616800300898129499820508058145,32453905642403350847595833979310630,372203474559489802933572223882201469480,4991680133381362016668612301355,265862476172013705378482625205320028716,751327671079381300143742187551609514912241527158018607,2795610133655519276993213843542020956319618368572647117365,5031294214637899650934769095226,1644360053834124851057981014944960557257275,11329965592705742302116361449866802615818326591,268524664176451282985383825773166531143,36348613616830967416983647238525513,24487601273116629221458566622823972569463329354,38944762046103104048166506657518156,45191318289781158529746954191278674,4555925234239507208155616023126,303082807244587407094082820692123062871,41216391921713714629284258033078872,41216391921714895220887385137386074,25962752021863252519134941309997660,29856974723799896564157659196330590,28558593474646200765710439315116639,36348613611995263976402144514282082,22068687851214777970012093631697507,30830530399283615051696364278157925,204715715527663444600999124053932511846,26449272401930183902095358774317671,38944762012252443247225932884709992,319035490404372015524014714357975716457,19148842992262549350840910433325675,28558870798603771284565122683507308,1481023850745019859579198114362189515330163,52093929536524157817463,138253991962742876746046859520825102969,2337505251030925999026462626429,51025628830409587632289772642438885905248468915489325086347902,377178135908714151525500190122170624356100795231703680,289791500535351403996074101564446773890,180791640716103037802978328794078909060,269408099157023010857464874322448136472502234062623368,337644682622696886934710375181049500297,285803329829580036330057194135986016907,186104251986539796595883853344057594515,36348583901434321181318742463746709,200727545634048443732645679314963468951,993845963730354090201080174089524756296421469681980056,157129178440825475785569305188822543174088672088730,206045106109543777319787973784808133276,186112527843532957567920328392394936991,26936109645076343599583945768342176,22068687852419423748623281525494434,24014917728420868575359661779751587,307089591692813817902043812,186112527843532957715494280982608220840,760338927966786844621247127364868306514914787930870442,289786957275600183955413390601866613419,30830530399283615249872344632398510,24014917718748576448615305640972981,24014927625896258540359344638300855,252563705030939839788697532302248219322,269408099157033899893044085076450046244453651451056828,186112527843532957715476266583561867967,92815345907744629510584244440161448595562310865601,309730732342969082876227689542533976770,24989711416483701102559725712347844,40891873368057206742228926537700037,12489800319747866538884340917679774812030407371,186112527843532957715494258991839089358,24014927634358739277657348667314895,1524633828094221989609904536887531498246867,180789044280397931634582743388680098517,40891804034951787901624815785349846,24014897915335315691232747059417816,24014917721167018437698118224188121,1611636444846032052761212015524481206031067,303082807254493345260005092149665469148,2341309521597240974910751986740209737208542,348267877318712142683245419468543038176,51026487198542791141874726225649425525028707017680995911308002,206045106079863439670147300489048036067,180781498580257865239828013289903985384,19358429900718753340938284327334579892807832297,41468604950067456086766,25962128092829455029901055595909872,28558593473437275036170014327575282,220660610242190476886619678899851105012,285799435458380908067667400713003307769,4268724344014864689867306308350,162184233775764140360870569237741703936,25962752021862366931282220647486210,24014917728420573355390289171452677,7552976174660364912564403182263224806568370985550567707398,1524633828094221989609609208833969004155656,186112527843532957568442796535563948809,337644682622688420911333418336500749066,4991680133381361948492717265677,206045106109574001498440136028421133071,28558900489820572638091759902823184,318370714077836973693259138017022382865,22068687851210498055109441380160275,206045106109543777467506034965490144020,40891873363218994166102640828257045,303082807254490927555939795688977863446,38944762012252443247195142530568984,59463573672597853981112356173369148333886686391015804340802329,28558900523671824005089457423029019,38944762012252443193167342312887068,311059554472671179879322269063951553309,37484250250168539914656309943145247,34888101768912445249659520416191265,36348613544294975410161736666747685,92814542933886252825460944645216400648388741108518,6228714463779597514417037719306912500573328946035108549416,180786691213873569667601768049503638313,2901971893439053865579837921443282954588971,87588030223630054821915057313958739831049842826207323257180972,40891873363218994328232227413594925,24014927624687332720740317417149231,40891804034950016888066559675470640,227315350190566762419493051415436923698,2341300881777161219535163002560616954565427,25962603507745050016945417319387956,5387822154583283352093532558133,2896650335486922270927977336381814061732662,265862394982954168886372903193915429687,3169277630613869768457377846074,265862475835275876673440246468148990780,354244615838900884223001227105633669949,4753995645838190659735691203390,3486193907448872446047034544962,25962128094038380849515685307487043,25962128094038233131441306458690373,7441366580326738010618409996212678842314710089478284981836557233820493,42269383506330724808859309045879630,3005542694289365972313261200399108604367696,180786691055414826935007816193742738257,13535766957514602855769062437009804349227656935853673878356,42269383506330724898931301593289557,13247584645232411431826389220323778929438593889,37321971167507623768772767603921762,3005542694289365978359956351844898689717092,303084186616802718602122595749840819045,26936109651121710621469832621757288,303084186587093367470663023254363706218,1524633828094222000490236733244422649811819,135574623084,265859879686846611030567468710196941677,303084186616814807565170953410467599215,22068687892318255800852101250421616,27098388722901556467015580289274739,4753995645838190642141626110836,305743048296170241419773709269246284661,265862476172035466043487901105787507576,927990703253169466154378442547320940739615716728247163,2482854357028740152473468802026570443395964,4536115777825355249546074100605,54455112777958980424574,27422946905149826026989546490663807,309730732342969082876263718339552940929,1426203646406363384273394832258,21905774902143333542426947486847875,26286993318060046896774012997833604,3288105366537777359709937374087,3644650234838854561045811729288,2931508511770089520916028691337,186112527843532957715494280982608614282,186112527843532957715494280982071350155,186112527843532957715494258991838794636,186112527843532952992695430557966013325,32453905642403350847595833983243151,5437327665273008792122359419792,5546266388730122256313482351505,5229169955971864506967905407890,5427395123654208079483262866323,5556140887739887628072771785620,5149944211604387308210647143317,5120204632899912386988392813462,5476883707463961467058070393751,5476944164676928099755417080728,5397713584015876623325587444633,5159816296010221388152397009818,22068687852418981315028874801877917,4991680133381109799695511458718,4991680133381109777699910095775,92815791955315706860669404624393701683093110199200,1666138785144305195157209197622216601211809,37322139526144040796913117822325666,2931508511032147689380639904675,1524633828094222000489941603380030085534629,1524633828094222000490384325211408151647142,20609344901607516924808611812545447,20608176083081965570449878471054248,20608176112099727232273299628495785,41657524977319446616675792362226858838780171883435,760349891013496713360023352633017666443799748428108716,168093117060717445231679977085205206027005300151213,168093117077052328071880808247320090990790454645678,13471261792859105785240637401434445707944924079,1652315302430981793917121879517798382528120207743849392,163706025371154781616953599482190788302644208735153,32886730854124797821054468377034102546341315056563,32887310717063413337113088666322112093838343508916,7405832655301804404521746210157450099587636540951109178293,528338069369770433664979895,330041766593454182076879800,27422946905149825990960749471699897,26773830569670458164952863059579835,3169281252668782003083959243709,4728297049178066305686955455784187424462181310,993845969037969559076463646693601009167681156938830783,361878330502741314091752496184160808334368890298137045258754911006589199061952,3288206919405948228712668894145,4753999269073820613670762746819,37159692092102476203906832300872644,28558593473437274946095822220039110,43242939167307185580800907216589768,28558900509164714061631926932870089,307089591692866605198644170,24989711405600417246976269611570125,26773880087272767395863820668867534,36348613582981044467807019990553551,200727545039833596032168960623320175568,5031294213900246060768500814802,307104498373771494882153427,3495972896744041673226151105492,25962752021863399894898354881598421,180786691213895330479694563797010486230,2765985240126282349265616979947581249819608,307098004867506436405859289,307098595055344753263907802,307092691088311704374088667,12489800319747866538846859789620732070316970972,2613538739745662274538548713157635013481437,2613538739745701888621134155118281042039774,307098004867629581708170207,307100366086913007689274336,307100366303112178082124769,307099775971259828217975778,307104498373784689021686755,307099775863050291858772964,307104498373648349579842533,307104498445846681106125798,307100366303098983942591463,307104498661913910103643112,307100366086899813549741033,307098004759420045348967402,307098004759534394558256107,2504647050344152403077079913676192255218668,305743048296184749415052800357401236461,307099480607159876518810606,307101842006574093455201263,307099775682994267694175216,37159692092101738279995128829875185,307101841790401311341417458,307092691016236518150116339,305743048296184748529609084819342758900,305743048296184749415160886748458128373,307102137334557287205180406,307102137442643678262072311,36672854840491326939714692990800888,307096824095715345620669433,307100956238586188086514682,2765983910817117305811022051633865435780091,17841979199965359313391569678112362259917837308,2613538739745701888620248441083411248321533,305743048296190794782110708444204241918,305743048296176286934423584344235185151]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 458452199405676170891839781917939740989009023174938646575600333778712355673182734401720240391200451412741750293265095692997701942694094835932955684029074751629682019383442178593144525747721490728202201847022945390518001666245992438974979307062807970352441480341007549874732931921657304933889063223786195042560300250000013226912072044275037544225086534507601313746490842478621248166813525711271280312185255347584775402637745335952443752491596581957242537190162517656678896167456556254001746921794702752675945806665159399529080170913124721888866505109298579303149455290504245868797303419497391520392108943984923877509513300481569014204753506649502195861786739405676119779165328638014233269057631572622920890538366014987670926964342983564707299940429182790963033836556708485147433111684076987296590561967805999549277397852509461264250462350312123564000638573403506536176707306086876010202709935038954722893547250257665564813918597114138540702690621673453194411379899206347415895609982762275691659114822587616743370335056378056720769861000911620833147860230365245800358735392579798324423274708767583753676297416411741973496602254647737118094964783176042674613911218006436541042603395997797594301473002845988298301583301145943374269624744330549211389485595510784813468370455563387928015986149878254250447136020638800904525727989168986584923073987491095378453878668395517719197160600033363374423811184501963966034043932554968407451970165124895230759362653305465269177309064716359703772047617326536520001527238283726836090152507292823186540326234497282950610833959989260251127204063995829908603973744825347365139361454532256648479251623647954199140238061164131699861325162188311856013738723387940368562334918263798562718465049576921526533029973979801351740686930297920969922845593100013062309317695350822400972797059089053004403536173889287073045945759543453583182924820464046088900266125431758519450218495292526370112761458610198703748161504094613398246695795122611911734523864838912308368595542071293745068532008931654551136638856942236106270103667636001473740555523356410395835871700890628785453411245864933398621790860580607270557683541379439655741840655182874677604570617609429754081611357587501555706800654375090426601361097141997419505431554164880305020231363815533371538373858369314946086357425748044205767447892961788931499783872083649155712860945164727340274346832729206319868892799016192213277217780467172779206147088980807539236159705734527017133357376160064996262715183003856130396564741243608944153956459895797715740490928610293961711900818603539883285247011599222665230599563539439113212991153432550557772993096695708640571187747579500675175912143584159845477723205761401389328453278854797751090016760563628309882350628136115501155953490964865631763522082860721741530271541092585073074980500866752297765057465145667449079701523039741261919297721136488504051278819005563301001129226029554223497530964752355488547242310092483002567403460953025664624967238306002366178074675000909540274599986014281596734916954160547892071923743932289381951092755162916136094658122569795231693615591445044195122373188268229598275615949559984687203789913647275003587086830311678373960782627058190739508040902033457301686721162131422044072240167524708440673578889426791203936045917909117012535456557926368766100663378201439708307768237350167985640656809549575754186415373050863240771009106732516589027107154011983042630584604048366532970293917155736702562841787919256640505326277130200999128438778122325672050298396304625285203182218314682303189681651856352616279529019026999964205096675608198997035415750598071682165338139343495096919120646587113846894482884453802215494282449048445579781846627492044614875440758541726236493285196787431811278647371646478782062586091952430402950271869499610899210369082856542098248282474279545012041466607749614543692951968914763579762395445400922245602141837435747148880025122383774332882918810411417259963923669961975931620760949318747336552465572172894213048231165379090542366371264635115690636277983159617839239107016537616298366501728583626742663586409325736801354161160931026129758868273083288754877389461202121979102738642520918873899823071170651616672666230736377)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2177975977045039327527820152605235309057025,2613538739745701888620100975307372582278149,319035328422428814844518722590063596550,2765985240126282343222758769305511493243911,20339662694106804660031618323319847569590588424,3005542694857550739783865175578043629310986,2177975977045039327527820152583231652762635,168831104307700759727837183830066074636,12132988410529487845262913324741374078703899661,92815345907744629510405947224286238669395464721425,20339662694106804778865399171257193786654331923,337644520363411592435929861687341356052,303082807343622610384487175481714807829,180786691213895330036846605238414873623,1481004571746467187767210688394810408145944,26936278024267008336379222115619865,36997412991305459100454209546621979,12489800319747866538862575972849637455063782428,2341268975356205881830385299460412090520608,29856974723798420806612965607773218,29856974723799896546138862640337955,21905774902142890748511584419681316,32454083870705731396463146419360806,9171381261204932511828412091348095080017296630266249024552,40891873363218994112033057020744745,25962722369331634455210688206869546,34238985495091836323404952289514539,20339662694106804660023147578441200143488521260,204720989895025047923078375341044831278,1530005232583052626827539876662878144664625,3680328935997239379821895646167984531711095763632113092012661421478970,17841979199965359313391569678220470654631023676,61873981044321438870680535505297254949735670717177855501145149,265863855375867962913309200400767259710,337644520363417637064811762051101103168,38944762012251852897356972601283649,42269215117469833962630544577696834,138253991913213185178547718289151759429,6228819238102832830536411898198665575206750208203872375878,907018884169950940904691000811413000282256318450996300,156867321842132405853503949265734341710,3644646608061215570974169535568,168829806045311986642802978378218902609,20609265639590651898085404767032402,20609265654098647177176492921984083,20609265654097761733460954863506516,20609265654098647285262883978875989,20609265660144014235084579724989526,20609265645636166547960479755932759,1383064405920707831359791469045854163571800,168829806045304732054867622475435775065,20609434005480475819603176643236954,168832483491746767561028375376466154587,168832483432325647298643600667748734044,1370957967671386056936131691269840238911890657045255261,1370957967805201417163056900149885376535218642663904350,168831104238376118413894083522633012319,38944762012252443301271327436412002,2613538739745424582797893724418202455643236,110282352079558660798148320070601124607288627444309111663400038,39025871835158922066182000131118184,25022819157882094581301360818718439939806467182,168830211743020449517901954486183040112,136925088326930760595301629074065331314,1667354885119034969399197854587148367605414882017645684,1383053771122908542917751762244712368837751,766340586849309717421547283345048724011006087406589052,1383049117608048065894042520344223421174911,5546274849882225553863759467648,13462201169893667029514646468366710895775139808579690304642,2765985240126282333549581198856612412265603,1383053106914905528616403717160152161752196,168831104119526621087579889357268849798,2945653000388855976034713552896750071518343,40288013329350044783752,96427464509346160193314179773642374665712697768545940126733454,1524633828094221989609904356712760077456530,1524633828094221989609609172778783705666707,96427612227549885701504663019357606892751314117168554337113236,12489800319747866528978398324268659101502018713,16227710467706179821688084836947180,1782784784843392458291260724462,42270324398794924303762783808034031,2941563158437869562961677030641,20608710943309769645166087969215731,3557386304838537518632940724839010814367766005193887355788417654072988147019683070,421300192474737573456730343580504896702529002646674820588546299155,11330003710312931325820559059616159835380520238,40891873363218994328232229829514544,6277862081623538661238220894590560770330300541696900240701,6277862081623538661238221543617764566868678423473869460800,1676260545256896955171206365308537044519960671220569419,38944762012252443229196140943807821,1383058424394796122671637311369066266924367,18824324472458768444223765541557586,2765985240126282349266649871514919418336595,20528096407648150403302350850889045,1644360049777642926700869471311629218846041,3054543357803358213936707766430932039308634,93547434945367169327330516980567462002599309743454,2765985240126282349267387741277867800401247,890309567208051600302838016209774438104807530785029062920159630694,44715231907040337171815,20609265654098647285232084229461352,93547434945367169327330513353790057201907314070889,1436808116996716155927594369992978168182640068677473643,40972983157109482426880936254575981,20609027921241969256234967634843010,92815390487452966512239362945906133900639045457342,92816594700467109479238984334722138501536892097998,319035490691580148381606974190956975595,102283122160,299843120090803918951716337,92811853903769082795605305731301316960249348970498791504614900,904041075565377921906117698301859367216473538402981365,94419037147318265456660911216824030682192777993830735152879094,126331820118744816004783367411019669349785047967061177812801206058186091494535373816698362,278657405172801023067062529759062647046060120659838191941022399468107326559741,1137874548059309592538688582641016819553069346943865712229611043429883907496715823042827210620414734898687]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 755787732256173416334037994503560335311720096393342787426402300964286195497132916978058112773802239594903297068008931240107884906679353373673390557431221079153822499846696370378957756982407588224067981823448504867053922403191599171070482870726508985530441561640765247456794867806619166137492506756345578591030878470576729516385135149494996750184760248356173826826698363835952131505050829128615176068902034014921795328867130436641919328722750534089592010283923535595735924324537645123757155016300911507630614658752072245065245017048743170405986020997044170205230608442986243056838673166885456189503104003426477410557181152535475069341601465841075305490349423185748299463560741673925581720919720978221627466713277210323512201328944762713173123529345145012563025528142021074832099322006638344746731791127618732377321647604564324280511277161923203191870348417430150049186566773374458878660750963782752085013447323837112188998548983762727619019424215087896090035876776200124492195196702140607424149261710301169329774937306048622441833509693659556208550625057550888999037839406456713097825489893335111269420377259693646478703574180945593417958742627785735884849196816836435097924297227399868425791381636848119078626858754633758742906208179107960051579828819655984202183337268790197605621042565392595698750125189880704689127680979319425016638807213439928352235024572100715301798901181060542679216511055933019986370124165381850272639533474358594991459289625206510239948685564186464787545363778289744229278186151887396701137324870552718866755822160896367384240501628043178084875911955917193761102494078870807167123583807019478013502842152249319585269054361107926578060837494601535553774538582080434959511163603291839444793403749827352505670991450851025907866522168709125055724695233188726504154690943112536626382958154683888553918951709009627196418406599095692372723503325332785421195460881541774307156269125061664387579341035890013613523082600165664191712040502244805453804856134239122121816170754926179623082002124434448412103521188126981985919414805198901070297937407965932064824305290509270481802940316913763282007122801445341014859147784472954444709693204781651518907763341626370857962012208321444073134608373766718343666927202744508066563274926917749995596232334676122773818321593888983696972244744597708846737783856430515643630585883259665399097568598881920793194435797234516356776858702396490861126866367608267757785833239747923553779456881993072481514397757865732783561438774418335620542288108286681598916685383032790380283488694612780354627086455289500173850904505621530459392428439690563629502925871684315474945990539911799975942598409330166440720743750616850601227500152801586286298435685761912981770235672071475506274513077118777249841285285797568087455629881103615962260562732451274287279682468883191993608153064767536958273446072842611363686824041014678134971103271401986614845304532984347074340719527537539976695806861449683378261618805143917437915428081432738205417485174713131018009009703694500963286141442565288999172059101111656886504155467239324998017931625562196022675396785931454005865677102382331616870355264618957018292818162514929930193123016176293132026044119839311163061073303015395516468455524731394469475316180759353759370626858847751128836405025013441847699020197538365479518230858152738819723982509639064799537384248049037188167906081615662419694)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3060325610301572770359120303726,4519250077807427460237441447227136173660038799560910843202699466949297736183344545030065085288865001723335551940093384615,1524633828094221988400683389192951549925288,96427612227549885701471991259023845843055196461572580725495722,2198832996892690588942999852982,11539956796951374467723499303067820548004376797004660435739245344825666706245200331663962975592831831499926376305841771860395424592533477,229802426698069166735707101287503562898730954695296325617545776739780567373820,13247764333598466981726921531977709508840495101,487120372339840460346816526694279437321061573043681068071692933119]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8939384426430053502139726354321171922753433208391054291889867654595301256584228640554675395012667560680997678411181150996659540360252115901992343001013086450230096946350530400447481717879295757227674920382171585247650931682667924791071585697840557782047865451142013854511261195867986994552794861907211486045788320062403695450933901181830468774032132079238018274154977607399520350623109640939113454162369897379254790304101426262690947907619304237679248581180794153235071136474184149396810395638482992719088218739451180605203818988129094171388562194089114917864944845819316018184013540828620460395805129658195576122200087029978649081256036447709614842427620448550380728403785192071200394548254931098548756624727820835448237193545180978720974982337830782512506856088183916834179821086706750406583551520351945481580468538831907924351772866594151758332790657324641541870701351325031856491969219145643529726598761072533908563750188722031267485540371489928766260443942318245678119864504200974563815835543382677542734108279885451083328945878064827744875923029385761353752180665537809406941513408706456735093935707554753757230007585047046183266898949893566051804636807698968023102700370513482088978755490294087565957483914446512169848803055757858062245556159141790095728286381016947505650356844266093255968758998732527648500888335118991735046629075070464230165162129791415033720519139796563104548468483245944295005673614009251983414707156457410665156206529454154443980677236067969427897644978913122768604423787261692792334880510781010422269807462810232114613116985489262863361115064404599096840359460072245222037471215351749388009798188475389483025466953219223188761983062872470677634411464690646293209866227735577020954522968940225118604108232231890275551073539800416833871652923038484792509467048680139361860873777888305249359766113899295511490952221608489617638986119530847492040671938085456388531101609185586000016704810220087966721305034287598070707476234986210964601402903199607287496196464212241237004040332173725286425757942161288053848502261024340399562641463363756300816522569973735829484931536399095367381768597152633316907921832755665938853530823587646292286714817647442428744067659301312982435763536330873536504114441771738855437819763197468698072134178361572634129903429023783390630817874978777558282131911942537967469271362301182527801476599784896928888728941228565979905733856125624947965661744420840114247326000835602095558198757380849650077306837841835823126272032121171451467184921646767683503257579233304042089896741153023815447893947679530868129491991949473629772859499340409830904881854808346368351315682345017824574651161609862089589768301871557196950425523199596796344913558349367198118492485279351466868638558342868693762138930035169718303531288024291324861015787679360598341441949488)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [186112527843532957272772423213578983762,1383057094192898005207434021762363069700437,42269215117471162128203851665414486,883692196341553593030756270735948007710040201649950307646481471835,303081509101040876746742897576557943132,36348544258338844324355649970379120,37970849813664483375029323817425269,2613537410111780598554251632504372954798456,568963797081648116696480832359025652336954071842870100038981218253304212036654962283686168959274820147577,4991680133381109779898933352826,2983764625646537625490406682335682154568059,69453588510927458608751625454188398403803472464104886367098747621627984398596615853754091163512576380,2548198542959277460316934557636408187165053,94017302636256075515629860738104116546876969105870071853095308,69453588510943372952316738626737370635744170730988100963924262748586079245857196957658492231529634251,107677697782156332955455546982673157297491663838976164132886994,3479275619725654016804185228305548730739825107,37484121499568750956658012177537493,20609394405906328288580967365745111,372204448214187186445011422085890054617,350926332983410195683655685715863607771,206045106079863440555609041424758807005,25962128094038233149460105430833630,1685199085051895914015898220603048354278323534860921597487499572255202,285800165773683075890510620397005117924,374189365104777905589210038617256006048644514963364325,568963797782527005530832681560444111367654171745082813816331106271302842837866847841569324155002901600743,904041075565377921905630841241999991822377204750490088,18418567331989838239479334831397355,2613537410436299155838422800463288764602860,17841979199966738517244617991701190673005287917,92816594640555477961549135815860435347180467263983,1676259814372295597929842377841948439695405161499728368,20609156658543574180631690551630321,11330156173430609232314494967953964940029991410,1034939117892732813243817368548175254996779124900521352349581626885664898918359990508575627764,3451291182377946426723750083739837911604774401175901646333616145603071]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1137928741987744853919331236521881045881944411277712367175610118593335972719669077997330981851389144273764182678354840750504234396433687860310941752492365211388315874652893601401104490970252985260200644455886795735056431284062763816064474081180369699578502302799059954956271842795972733996202050318012152925320540848685452513050880023889768488482614877160091776930867053525454678736307100023542619528238482310418217795408484481872021916491273925540976224570380575812073463876582355070009842525710221493089401697409189066951018559366078830863674004235143590434389899732057035510101250796116789078672280377050852842434751579414034096593937982906992105116142886254673892321498559370831092501443594117655227245502712629108733812027983090390460984183921424226019077814202450732670147079072164994535335282436292383083422121281097271907770014794042632712121608382366427579119333497901243996483322748811953644447066399427344659995730044346618875319201357750058103480470832582587622311919678151113963447158661823758715189808228276998389442225412609038474687357773697170711468394962394611625011766506032398811618983642149241113271810395123629129908972923774918253666077810474578838670207255883497373652136687795239575600229863424862553743833046599751725697762230585850153083141127276383204532674133398446500279215503245174109249880012708794113908527902988308243474891408519037803496880716988023627451633432166782817862280006784140323295385116797133653206993989118245694561149831771711557748705850985555979875048603982894649000700676585322138129261252902405967705181598952805068914281790717424076976939011807092559600669401835707319394686356267499323484358712620149513265430958955448537301606620558178799980164374936247125318217698230016405713829296440873866804391428565478035359047015453167053602887482763597713962696005364477839980301009327173628033882718984907086047759917650498680425907051958127105369318526546849484829537525346793052781292264927886991325540278156330351216514452898574872900575580595188116976066316972432584585170882344377681325534086289645610733365657926606608472610173539239735299800054461556293620342690921086347824635238102275857824723305041850456407276737064972675815900364602498533578885600049795803419704795001454577190339603458870767881236242410627667907159091550131143714471094738073191233719021469358637389523522587654879912799037168097660964531433154611929630222799575936211873890174813511144913837954226343423693182946693304668509892514977167264332133346663541668822296282307406649189361655576103781920888259384294515217954671808330412852295313397805578304233107201423181387342671020767621282296085218204961972772743031383655357459509722596823934524645818393877698675827747410238697958431548960361927705052842522173351270599828260105477957885730971382479584688872960435272612487437342445836268887390992205045107381701017967037618456198310239334876433845439688983416883874191917847926465969718818035257145884251086860935670509153640776738036277236)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1524633828094221989609609226821979234015756,5392407333373128402999668197556296151407946487435883495159786832927349,1034939117892732830432699708830693979334253846091676798670938390795529191854335372486781278937,20608829787971539804516355685751515,1524633828094221989609609172778783705963229,107871944737768456139605234867246382917067575893193248112483041,128988849100663500943737926895079557099508165876455,25111423198109535113332885581654124277511383157483258131880687,168831104119519360743647888509736721137,3268295909090913988742438034162,2416733410593332912086616513269,2248356640289046589891889732342,552514816676287322310941431,3169277632975053034082530237176,186768216868048416360783676347496110842,8478221253777267206093351883146651688933614591185070918447772687447366851939205042246255246416635,36997581370494353021875997641022205,4991675295168948019971099368192,25962128094038233131441308874840833,4575698425240308019120022461186,7441366580326738010618409996201788477101776130325249781166719811328773,581530805432814117352053510,2060145019191591904061881326343,2060145019929749903983484869384,110720078634027214465904663184691538382267825101578,220665883629064880959728941110247463694,21294430418506025786934206514259845263562551551954648928951055,194748884720298308927348689736665649560902680288017,8762912169371864912962428359252756,92810974248347523759699649386025763366454081723158,3288214185357366171002347068184,4179560028158991884237173529369,8032388858218151860399957738625819,206045836910182513462446967124145249052,36541956938209240966662420811063165305217582471965,1069699889406013868998261840672,22068044119972070678404813124016930,38944762046103104174287089580907299,36348613582981044413735236354480933,11329992833241945787864406443752662893932256038,4753995642296361760984998615847,1287202962679106736687261877935975113250463131167529768,15701532284777997408693951039669331935401220907,26936278010966315509361283783072556,70713415551496691302927456543074248796921019621995924875746094,128626952476903349506499982482073733491803029904175,168831023039413062492674823270498179889,6228786308278691303830858555485959812455237087472497597235,41297501643060979273122206795635509,22068687872975442687037827812203321,1383075706873869063407804656958639217974078,20339662682807068621645199697847247640713239359,3288099321908715335158465960769,28558870798603771284565109798116165,28558870798603771212500918690421574,162922026804304582024678341265604980660350296234717513469105642314,546329209269126762632302446688593689638892361587204096438724303694,903462355100236601343061936721494538136095802498515486730455882579,3169243775968500065764688534357,265864829109788672645582608886605028183,204715715527662235232439632857025092440,41216391921714895130745019278203737,38944732330706457938608985564257117,2341268976410901087159471533793017685515102,364228998753262976376489969407509437280,30830530399282434243902862874024802,60631087196052182378231477304832328382106370402048285157739982077133331305,4575714142751846661379248823146,22068687851214777970012095779478382,6228714456837107865269747637016465564605525986262002899823,25962752060549764190503218990455665,290370052970161854091564477485846026588871671232437107,4991683760158820860556136323957,1017796326450663813898155357799849828476367701811501944,25151990491888110851714699422800762,186112527843532959044218351226125327232,1524633828094221989609904536887531497855874,180786691213871154472293705198686739331,609280023460873688645244476197473832630766242129377733720954880703422672418478751722214888478324931271558,4991683760158568623783234214792,42188273677377107017626805135154057,3379506133955632696903171243485781282274291828210581147962248256350872479920823181,1119553376611930238258924976790311678721527968246209422,212690516020817067208064954489512500113,4991675297235325636392900664211,34014232647260450506971616765847073281657789413167633436292456676602256279,220665883688493256400344882080453663640,506871652715081227228614995860055949163373353241064462444524739481,28558900509164714043599923620649882,342949585676100679564136958459262442395,265862394982954168886102676221156924317,17841979203952962171089765998240097505706285983,200727545634010967032489831789606673313,1677031148742571843706129654745170036005796,22068687892321207279888501615795110,8478221253775324537201126154075732227026791072278428511608723870996104501819148397478700738780071,3307912409379988781548408609704,200727544703063131495139386151300012970,36348613544294680118145767019420587,265861258920425936322660413900134554540,1328608593064991692509823165238138918017971,168831104169051475475754810196911070132,252563705030939839641123597313348869045,29856974723799896870402433857526710,28558900489821163023974111424322487,15701532284778403165832002708422441333038652344,180786690887019920381739585985157635001,3268310416200443119517873314747,1393962083591568819405564986185171564764094,206045106109543777467506041562559912895,3486156429272598746064541981633,5516518345920857878089835912133,2674044787859239593324167928774,353595011656118440685056017081438378951,12489800319747866628017232672046712051820927944,3288098111949878052395382512587,186112527843532959043659832298926513102,20608176068576627000864955311594447,168822178353788191757392843647003925456,20608176067368439159115060080810961,20608176079457697319223757910580178,168822178353788191462172869873396587475,168822178343872581299343827830370245588,168822178343882253591470572186509024213,168822178343874999741332910642953460694,168822178324069168038586445271788690391,20608176067368439123077460526341080,168822178353779728981435571869367573465,20608176067367701181245925137554394,110354703344505121833579079453568902874601347095515,168822178353778520055615952842146421724,904025729798185958063194807965137242451791734156565469,7405778778506739368453691379993345640010723373884561955806,168822178442919874585940223439740869599,311059554472669970953502654434776849376,29856945013239396743133605307784163,12489800319747866628013601614673033683108273124,4991675297235325671585865571302,25962603507745049890820435007544296,307095643360067401065307113,28558900523674185242393891063208939,2983764625483357318853965476566567692901356,307100366303098983944166381,34235115409672483733108517895562385371689488372331399348522841413100084210,29856974723795764439373782738967540,8141586158628819130934744450660123121291832237798641998837,1307705524235362103491457352333503247477071118604857828405319833852923,3169277632975053031883506981885,25962603507745049926866827702443007]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5459269509101999046696563446109055081300666560424581227264002049962108597009517649394097069005156136041031129882429471943114421588838915274463449048515603618823529178182429358212290732421174884141895657388654716236859614412226507212998833305713783241502448383274959811665967950227096044279771729632180130567726780342744957207313205162726164841196058277946639968699437837742136463340147354941290376894904513505182781137925954870636817318241535798741471660391132177693746679465307122336424226929157341606155184915331951590547645977190855406346760125359546128516206275205604956509751006081777312337774700108687669017537800064645170626938362152661221209993198060864705149979869911866019336892330480516353162196574005499487646606125212344780413019280339194977722459830245630200810445172355733183818874637947620743349923071397949764925202072748474403252011485724393265111691886850235366584857923451538802604970747289536962118429989896824069399100465325876433107761682125464998998537988829437323922185438137729034717078899045692826757631994850526980466868871243059311122218309900362622034040129498215256698002571464510878246607315966707985295409753822535468546731775860619132023385466123499659386307567281780500901764992158286646081568407797584785865907178417308942540580280328937882263409785668470681461976181107467911910194268145217591030294854919826777198325231151675011010466176032056071708681956925279631850859247055032293939857703342906539490298036995805791027144519059792235009580382180078835980981506185393360410876698991496363534577705800579549030569186611000268874228678998552250328926848516385771323080326502812037592438213022297047801842699783431527107781529086702789612933353180312027414439706515608822302291369153585034392449167239222323553719462170985740503581298243670384280408230037666987484750091489548477405898334400091720145980145125687091527881164797000962061643469445669992552366687645283258443340446196402078546832754483339407451007013632516089515860057279987748136181197678308196096293090372340653545820710124210938872607253119268848759006655739512715979579385536130937191954146629038030212330955205945554128220019474427060738896340348156948619892739931964641712102234493085485366062778184164945869193715606868024217318170284662400445722905072370923494381777873921715005503851932974028657812579628287614002578711897865233441766184867860012541342772892858252284236091763315861490681509770058376490906224981706200547776234056223943566852852856302215467793365225526351749624369064328955260623710184322182358542732787945151852541869608318968168314722687728649176576881982037179058815788766439387917874439387793220169014388903851410967584693371222124250128403956462881182133372227098032450747189349987419147731064680725680753464272438187232447680908973717783485167674021947009623927230227623145312904251583560972799477180379637035121828898976433941083609114431650917742107657785757407868607856125625406781856860712750781063536052798170419899057784433794202396938919451604580918398832938379336616575209990978992071289132813830066938815497179105863829065937978827472065087163575709320317821058722098486174420200802280203220502392063798665427397115950330887888825886579867963356574518468291450205353739395171505776424953954265384428737363521350918031765482866210530197105204075039262260002637885672283736661603847415480109144522252533766790590908951840877688314270366148109310079248475351318757425212267357693388120137963766057556419890020715099102361098658152640493089440466637764461686247249270573707662828629870335930518147230897012107317284983188129995133425372103709)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [310731423910927149884644353,11330123517623202208156931598945993977303735300,20339662694106804660031618324436740277178473478,21696115886713367581569410883856090192613504910596813965335563,980516218044207988565208046608,28234342320872701009443107065666614,310731423478581585657076791,20609037850156662087422207643229240,307102136325647616044309561,2765983910492469977372519177191936145366074,307103908510236331661466683,307099775862982121600982076,8478221253775324537201126154075732227026791072278428511608733840530759814281813458710216206031933,1034939117892495671045059344979947781619481332065237855420986800658704162819720263364098759743,1069691426925276478632840240192,3763492480380742175149576854599,3486190283032686928780483107936,11329464629925234794331211850185091446995000419,904025729798185958063194748533134729157037499523275876,4460688102808745235149595802857950492928089189,760341120219373518709685990846736519116872301961747558,15701532284778240906555173642831264095823862888,66690577303360200516638482261790904947753847081882024176360557,615380728382023734243826798,165507709779883815324973649298470673520,903433027818917743534402684629296793525177493503025815729182350450,28558900523671823842948875721415796,760317002409124055009914047758818013402245009210711159,6890860276409131859471107772111296903333606669466462166140,1524633828094222000485218966619607462485119,168822178442911411219633093709824007300,2608864558515307046496344386132501516791612055331424989740124286626133299668556934,307103908510306700405644423,319035328382785717596954472406549666957,334986064332213170994989147505012120719,28558900489820129916229593095511184,303082807254484882779267789745174092945,42269215117471162128214846781693076,20608839766454406722777650705669269,20771703161649864030567636884462742,20771703161649864030550040403451031,170161792854836449482557498496041032858,170161792617151962825190186850931645597,170161792300233266368111272671420816542,168822178353788191757392843639487634591,28558900509164714061614321861696678,334986064332213170847415194915335707815,40891873363218994112033059436666028,28558900523671823842946676698160301,362235238245800317398232869133787471022,11329720546191831429177296387384487438121704625,4536115777825301100790985235634,307095052920141854283799736,319035328145097603719424473507422936249,15701532284778403056886023629779492359094279354,200727545039833596032168967220389944507,168829724965197218974504329679434325181,6228813244119153518723571763990166960690552828405149965504,20608176079459025755046030674500804,168825992159932977289641647120147553477,310731423910997518628822214,307100366303112178083699912,307099775971259828219550921,307100366302975838641855690,307099775863050291860348107,307099774854175805069991116,307104203189646202951802061,307103908510341884777733326,307104203621991767179369679,307102137442643678263647440,307102137334557287206755537,168822178918339627212551459005925432530,20608176079457992611257321358630099,356253711046496156823147070469241380052,353595255054926325077339456348680690901,351601413061248951267983745758260174038,348942957069679119522176131637699484887,356918325044291887705864444377319972056,351601413061152224214249216136198593753,354259869052722055960056830256759282906,343626045086442728976826373774516526299,346284501078012560722633987895077215452,2744207168643302652970965173665825222958301,24978217690749282104798729103309200132855962846,6228813206115516428318190507457458707338423374938097655007,168822341306323533999850955709540113632,334986064332230098318061331511068466401,2765985240126242719469357084355943376755938,307104202613185450648378595,22658951087114342696417313383865929538234883300,168832158656251441906094482933015256293,6228439048539856311063986192921388474684971556735734095079,2744207168643302669898730769580003029818600,334986064332230093742854463468311813353,168822178442924711617564414644201725163,168822178918339627212551459005925203180,20608176151999740110312221243645165,7441366580326688949806089581622424085497570080915163490940679200840942,168822178442925920395665954895064505583,307104203477876579103513840,13535766957514513614671322656525515148651715248865958305009,168822341306323534147226719123111714034,20608176152002101293577846396034291,13167962004122125993604153835574348923062388541246444510452,168822178442925920395665954897480654069,11329464645880271367343191649681206351823445238,2765985240126113960406054371378305211178231,760307501042462914639459527770323053570053829772287224,417983469433201189500738309209327491455913356622196792773176302841,20608176118145094740609528554331386,3424120580190296451018858223067606704966494285562597469730913707465979,319035328382785717596936458008040185084,1383074375049546552006281293523749727247613,417983469899142690917182318765521688584947288761849536179060448510,2902096847279968426412012474067656141544703,2983764622400658860618617227624164947270912,2765985240126193182518036399291826097790209,1383022527774171005567774797343361301060866,6228439051099045391908450788205169350808774122068548623619,4152249781058665076662016800454262086392658036658685662762855798250756,13069882280005119743001106027832771724129721710467921059077,28050395789628903723804940300043905764024136375175848612507921353814416646,417987085534133487847637211233862476339539454436782425505909546247,8478221253777267206093351883146651688933614597175035735893083867541501022423405716789915272977672,168822178918339627212551434815595650313,280462017272341019222127791720414052743232865329114419234464909710218018004234,2613538739745424582797893724418202457218315,168822178918339627212461380416308256012,20608176152002101293575647372778765,20608176137492630274954264406957326,168822341306362220511522323987220569359,13535760970107591398607031988624113805542737071809115856145,168832158656258695018056092773062155538,3298179350409077466809254386963,2613538739745662274539876968908487766449428,10544335661741711382668956549456555803940999987762474425621,760307502113160066226156353838544343637126606863047958,110885002915958895531387495142705524686714552514400199177542935,417993112704451630518538349761706969631492539007751272491164736797,303082807244587406208549013370039442718,20609394405905148075365978385358111,2744205839009490293165354445438215123770657,26936159154215434277492537510370594,168822179037201213796971720873956777251,2695205175657470093634663558421335995522341,6228439057311007262524672850714699250302261767706184359206,25312290480581037828008196557739621921562612951298845356399913,343798405829896234627114702243395238328669533090489757753908608473894617161008,20608354416571813961219041644518705,168828832142977017508632364917365153075,20608988302327370299265200561855796,20608988302330026666449407849274677,168825992318389304531473313592840035638,20608354416571813961219042181520695,168822178591464214605334802639930793272,20608671370334500128080759590755641,20608988302327813021100954394008890,168828751290655310164394967999556623675,11419364587442217206105100276417783672640904508,20608354416571813907195642693983550,3424271988306078258443363282604527941917507081332591616893175258946881,168828832479736607321509974706447981890,168823639380596201753711564577745149251,168828264265234394896695757793676238148,51025383667046394807761249068605551820996451053584843201322309,10544329669585667348322283056657047297394652865368667102534,20608354416571666909717002950843720,168831185417489813480774727335821188425,20608354416574323240859218006023498,13462201168067369856668034848506476322915622875259474550091,1383045128463657861191380121408300921953612,168823639380596198802592844742656826701,168827615228127077600628442107317067087,20608354416576684784388618722647376,168828751290655310164124745424844627282,10544329658623602165290113877465517444591418186081229086035,11329464623280799003302975170260316043903999317,168828832172687577565857524239651216726,229799003175722169552807838132234338981854355814274171311475067448206851317085,168828832142977016623008327265543495006,47487439170819685450393060874523982772806423077483629575836871137548475745,47487439170811248559722175737738620203654112618495124027185996671329279334,186112527843532959044182318031059852649,11281944635028561565486627453401974541858844707623979460251503219835756243638226316307832904981870,8141376650546379177017126190791409834591580829625416588657,760314709092248722751663093251936597048818417758410050784287137141,2608793975180567887190905646108924934543815559039745325328845540588958317983931766,883686971291799192695646029586637911693633166180268042593209785719,1383022527611782966049514387902368578313594,168826154864909335930858261658084973947,128988849100663501673904672624473657025350789602687,168828832162799773877705534324527865216,24487601301033825271103193762853353527910997377,40729594276932776535083889500822914,6228516883733849249546332457424328202209463753221334998408,20608661482532877578846217941032329,3486190283032686908975314673036,28050867679205963670054971021279494820386413211203781835716004712527535511,307096824131748540686212504,168823639380556299527746704954421026203,12489800359626816159376453652197155524783119772,168829724915638504922364432193813880221,5001584849780512965636925627808,28558593474646200765710439046487457,5397725662351834653604645379491,20608988302327074898894529489051044,28558900523671823951035279395003815,307092986236221281773493672,36664408835248551948159162307660655202126579214719224344081459831610908076,20608651522178586121360400470973870,21410109355996627612303875006970015903188393392,20608829785553541257845260398927281,568963797081517740922893315720711359723958046425947229119271869966256091890671925492727142265075926146482,20608176152002101293591040535338420,51026389100866320602190994426716401286976073673209649951546805,1382991286940432427859430081078993934130614,38944762012251852897356971795586487,168828751211424727879597649913987997115,20608978397602704917059054470700477,23729375882526363240018463800655473403279515071,23728945763620733150354675820055576366276517313,1764101557988574506334463242517676162129346,2744207168643302669898730985779173422669251,27098418457642048744128284333645253,1383057094111788195597219964451046793158086,3424120585413776923993557555572159635526955453063480105154765534633416,4991675296792387603650521898442,22342975007582176622845877748630554500947656940172508161430335483306033898776231517657,2297544845495017649210711567866257751419016096541843401021283166551816696454290912,58862272055158054818369223490056948453296318326785372968899137807906348514,220007841478542279850506846790506061283,1677031148742571843706129690780564124736996,69453588600573953168116508226477147218008363474671664891592045738338516638896599177302535382325370342,307089591692849012475731431,303082807343622610384487195272924110312,168823639380556299970540613720418295275,7171852679890422127084962894802358248314430556230561673419812657470957,10544335661743718466079682594864288593653831229036463300078,165128314723309862086489024617695637663432902590915316773720549115654311074988474046193151]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 972393264745731777106800557757449712648271925628686420708201768999539232370758780954223014140436201490245018598155280054263482519592026721511893527179904775366685532352057707980567977861887191713228049226719908879020583599426677254975769666623429761255032902810182997525012983960749064465295119718070939571505479668309020715687912457477702603695750759715958324899572058060469877526682756604541030918245756240194842048947394044624515182422942422071637623977807526094105057409090985549802388873591656858895128223255707989345336700299798315866888445861273777605517100025247080070718330525604224333614910754347694691607607936075565345081009350358224685685036961429861290680131626643490149693020192576175429754392866838828581602136346357908650334193013229746901348971327637895613240742288348724956501516477630724033110106472422723069941190699953004763232300817175794677830963848121433762444410122008860016443402769719633511364141305194517719334275323921456738781096996665500294880795477887820542453428147348014853778547569918322241260332618059207958048273234416987390512748035966772861507697136983829888693216073152320871336435055090801439852090352907641837261774610319923861608073892539949297322909016330179888859850170176814677277610858761087147523797161919586427302404617554136701298706195358896832896050824527357820921913671521204909898599196770723097392762350471375980113962434463030982613031810508395339478619469060977402902855472042499528327017390327598228967007978737450276829512717581591109625143590175694643300543849757397202431493707691995127495443336123825841345625454050134187476338351712224009169549798897347857613293076496953402354084896541461273362522048704165802417204453059761133017803973712642351445801735009314916089587949705705774150819445422634167303043185015750475450966463965666660442345696485137889613232154148675801316711041792020138399670137202144073407784909092731156542350719179460052517401037701436142029043112196109899830451982725677645705436842685742432184622950492426896204015824160705405832458876179928252632099594668826763310639105885386352615434396265308468738316280985648966675326941933631861221093130546372334336193201246233860028934416952181977583933903513730168059248141633548161145347677298061063361489720246359387757761984662490165922604019432293933283792303110815229894006407988783167979532214765500760502039022388687449480789558332902934055029999370261221229908121479759664294472249631189218290021381719468225058389446553673399841544596006374475853516414924809067863945307367336051533029819534116812703299253654000229221007962327185937491037517293064212667328872739238209555195238544407763133621412407140357075820458543731002027926393129411571064000920796867004180834600836072978634614028983473517426034527524800458922784867759973592552727084779356813736592752403142028928920751183312515115601496099023156045805192278908244646341892396122274543388115910640928357024686728033059729845458257085604458703268270787384824841441052162816777636078522469042395632039130513635827186462454733584758174562036973469278956784275468927814495695854416806224974849693691000643489365765487046134181890001240776153282831110743384962608663955533947230011025646280116468337703583099591243243246267220275242349761229685679526358450890034358055237293730833188303181129994183351555119328875257710247234269468120118233468667198061396193736457494567332440682974876245770418858742511208028274555758394585040807307028065217586741463329940680416289917451237377336463385701810378270344186063679827715855571598102086672017856834360723250711690532702008410454801194665528538934132657538738766798871270353751249225752336417897789647685010051047823765437908900478548184577063374920672978900916192243888545225639005768730433027867140404849432544407694798639357554543587477574280988309490245034746074712640517160330133897245915008531369825445868245996621169341696304669892645843505092911424991535126198738800008801478108507957786676931219160315866035998979045415523949797585309983893762694083625363553350969099288708041569018843065597676228918579920302636782715343689466405640118961883907000813950331218063266)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2460603635360447497464552888537878359309329131110240768994697170066700761374498305,20609037816302606725262097200193028,168827615198400797522782963014339927557,1383022527611782966049514261783986825895430,2989209143192605620283054048391831427620360,1383022527774170949955711193410534378348042,307098003750571934491090446,5688553040568016284774577449719726260613871111887747723733063045245573044464811057791630406075430751472557596,3774810533142462558178595676710219436977511739216734150974707142336040,168826154864909334602512438811173592618,4090934540806462212523238597180180758476868853630195784584479707434819085041933869,993820391912247329457184387429629571944299688925503022,6228439048539856234840736164900355426563493060235902426674,51023372652720737039383396098030841992929017109599970679430707,26936040320434881524086893888020021,94012104309603214657062382812210760011081889834736866257444407,3424311485839581046473134710166414486587477654920430346331468077145659,6228813244119153518723571763792069954642533452227322682941,92815613549338165932276914228732748514691194494526,20608661482529335803984065707122239,1383022527774170949956301633336081159855685,496993401694581466598937964389612001542409205867354724868857273927,168823639380556299970306422137990258249,206045106109536523764708138832599293515,2248326416552882041053756661328,2613538739745424582797893850521191046848081,110354703344505121833886088583311677182776330690133,91606012786574575342713579363899172356328901202660156195151447,13471033123108535380075571222359480815063408216,6973024273538446964299935843731255176772740004663859337528463175499531881986873489895844974829259480117648996,168825018841956498407610219928495627878,1496454774608204464511978438566686694120560096914635101026192076152423,307103758792420780135456362,92816371774674915973463726443154018558982397828940,55317535860921028050822953474189623922660382581496629087254914604326534859588947732225113958769350699572619485005,6752628889271852003103911917093724460425896584275748803318231630542519295660471703317685855152998499701858126,610545025103565217545002831,20608978429035072041492743801282385,658902057888150384533249874,2373978623393385635504228737099239473454931,5159816298519428970729351323476,168822178442907784442174249822299889493,1383022527611307546296887740640203324530518,3288105365504759704776342019927,26936753379943024444913925890678616,3644650234838350151290476470105,168822178759844615819835260953108455259,14117646591067907323718016650288988,289792312425955231400448764243579903837,289792312118946102543370408370160410463,1677080330746432293219573756853074242183008,186112527843532959043605830885376696161,36997412994932088985228958893350754,319035328382785718925210223259301060451,24502874150370311997626827445575524,168822179037143183881746559992517664613,334986064332230098318223524869328215910,36997413005813306805476158987312999,3307912409380132901136410025832,13738642069478586845172271741345897167610060649,92812134083145026246327398408058839511247804800875,13462201181586750585711464608929853990276369039981756718956,506866428351887826740968847706384272673155283735963617433548332909,993820391600178478735871341260457360785255917491232624,908369943887535272193126169631642915997968844088017530515384573810,7602099867357083295585325327482725165202920076931985710963,417983469899142690917182318795429643008661554329038098772164452212,3089879209055302469239281806364699941596962620283138940789,28051636129848897650489238053251262082745893043734639019526516385199431542,5796806539405669990200460905485671411578851360999748298134676323213177,2727413941355246169780990936112128234978962028829651875164929502448142722969739130,552516585762063017159106428,186112527843532959044182324624908099453,168829156453515639215261171151498649470,7552976201699394393393620786965727048566540348156914442111,280462017272341021632387702605225873476163511168711205089077329720286839414656,58862272055158054818369237009214708155701091337364077627877803992643903361,28051959691998249716261839872238706599193814200513944963659295750256598914,21371240244679212185802602531358240446827859849944665812544545511714976823903776776067,882052316067471101806107149441750756497673589115611656090232627076,20609146777992850488116908047245189,2341311511787895842881568415421790850326406,3773548325494663492370518089609,1751977272985679554428867920573510701669291920298755203375407920041289365961239213929254100876,307103758792420780135456653,307090920200847634854846351,1882430197407301783285924334606382912119921791952430788902296378743326600775966613,117573271440153279222634668591675129447330620181762249128472587203021474276579370473902703705403989984,69453521541316287330051131380316529822691679000324225607946037737414516648048185696127159575081230335]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 661055346256428321749602466916518567777764880209506026311760466912646806637695334736622984212232006663976422279550906931416859183243951552568342539881900080391371230435179796576666126112282324433297183324674900783702440619358239805371024300197378145665288003064971078030339902639521418115889177674361976318971305035815746365976001947114986922190929603889734019544580931339353328629756846249525866093665722482180030743444991465939505500245080792469867283614329087073789941627529697985290672696109988708725012040902273256356052200113249562068232541468148017309434154358565628866921744280257301324807634545638743459280081754573876587981635790224102865135987583372354943887043997643159269020824685086695229555809174634675767990281461288978653926182829885208834665784191254424016466704803994331283203388210217719081583643521816475791377232543932176814353731659410593942740995279899639064500324646452589892763677455202253831257155379760312187678678647925034885363733054986931765731105432488804284031065799438971200463501705514548172367696290517030323483137729790427425025785043255910644101399093742753309415265946813170739749563497546220460119559912030641123605231846749760474740636333888443828251911261635993492027199457202976039236306024527002878768577343058886818855678813146804975743858035773453911259810021132016100034732008265127096247155065660616779553024468774229882407813091047135964709424846504982602884403289290981357418339764970932683264071716662919655367421613494984081133441719008307791428025839482029158729232945045061009495884780059981355382859646879176091269172138650237203138821235945469806382431837701884597371417196781198065130431267163340549185513858295154276830928949480468177009513953326471826444728043495946083602237702159912030796362068338024949157764381226702311618771751046931486130036329581579533222017116913146199397816931029220989785137824210194355353935733206450486698497293996739861011475415261188575750085635922884669606807646581813577861973599071835993712870925753323012045357708747353096678342006845296155462558666376829955335254039233649377787801280333613801390915458767148151730137666280673599342309655112775238863255675126508246791118295352826893545526293010601986262744506292852799596173450206400760220509157587878699721569689118253101270409327879772539681556647706067042591652907744350790115079677748109738513581459813515561415167720611494425729276829050170773122573811169518898192754975751612938631275780756702384198430710762501867213189488013268882333948486797213394533381298074405061292120218784971848931158083395401437773605258050701618270356415106526184541187669479790432811057575092627968290532456360684238762420833475264546911935420629209139880153930374271367885131943261625551043354512507470370501359035232441057802843963597622044135304678548868336538452583787670903205710569392925183171214389395699855085653113091782100556801222238307737337534375967939253223177427865391694117191134902417344141191897082508169357792411507768766989172125186421639304763172962960691878122083051138054059447780902326888957329579601522072933033616168020020908036138968439283031919800409734806508628701390502114562165047303250104145717651728687790970080525194181996219780241878692308584736)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [307088558873510811219009588,307088558873506413172498485,307100366086776668247302198,303084592264996000708870578924295561271,303084592264996000708834550127276597304,307100366339009033705824313,307100366086734873920544827,307098890167064992061595709,307100366339132179008135230,307098003750596136631803967,303084592264995999233095024230512468032,303084592264996000708870710865690894401,307072276311779123768197954269482524739,4892646137836059539611004149828,4734189810446059357409242488901,4734189810298395324030925643846,307103908150027526307323975,307103908005903542138445896,307103908005907940184957001,307098890167084796155797578,307101546462207011358777419,307103908294173500708757580,307103908294169102662246477,307096527830902052632141902,307101251638697344618471503,307101251350306426884202577,307100070758723105753342034,307100956454758970200170579,307102432518495661623550037,1383064405920658285948793987886485487231063,2482868979834837340332859417968584796938329,2989209138729742545417362954835951184257114,3054543353178562730402330879462850680856667,2744207168643302652970964867293506674368604,760349891013496713360023312976620463778192585855869023,24978217690749444344268517688142536109497720928,3424271985694607768107229631048295902440268005450940375130103750336610,303084592264995998936866233137473265764,2482868979834847246261727100362982156410982,1370957967671386056936131592185068923705839429488091239,2744205839009628979931029968900758398312552,1370957967805201417163056801065114061329167415106740329,168828832341063142338777450707891527786,303084592433371562825387193423324520555,307098594983131015152935020,303084592264992373931411735036771442797,168826235994547749209194130202132226158,307098003750571933954220143,168830779789156774627119493291257897072,168829968304583974101743376722014183537,168831104119526616954788625499365318770,307072276183024896315923021374716911732,51025383631119395291377620311257265877276760726763624964038774,126335341539640235991676924871603105908184640826645726195331654096286326279591613954105463,372204448214187183493388151736771027064,11329992833241945589760149939976652328700190841,1383074375049269231674602753784011968225402,307072276311782751577665624770953355388,110282352028676482365039360300795876361356567712636662498730110,13462201163316374383738492896858586757819609701578172801152,1383023860653188704165529812345554406776961,2482868981214209555635069217866582331760771,2482868981214209553217217578637323445477508,92816237932106723717680947267029097960464590315653,2482868981214209553226515854543180647374982,362235238245800314446609598784668442759,303084592264995991410576636665466724489,20608661482528893082126295604142219,168829724965156104426879510251126038669,319035328382785717596089706510765465742,2613538739745424582797893724240081035141263,334986064332230092562046549021969096848,2744207168643302669898730769415075747078289,2744207168643302652970965029544040075632786,2744205839009490293164173691560367239733395,2482868979834837340331087449693402205266068,28051636129847491555174590626103621558396653882239988580650099746873548949,168831023039413057474565929271476756632,3774810526714661305364173088726436133038989434039879539970855032430745,303084592265006881778162103817177669786,3424311485839630092317119125029138989159014889678645860494906692477083,3424311485839581046473134710128294220861213878466275925341698894602396,1751977272985679548096046139920314091842395545142136636554551524943494792093043524227842973854,750436457287105245001270064412609136975904803936359491283998679199,117573271440153278797668421440102153783505458103475979688291489212877988875244833598806506917556166816,1287149616531119766429520613363139366801217404167168251,303084592264996000707753664211979510012,1034939117892414145270617256480257770531286431086975316234838387297842474814321663970216354045,47487439192216066637764919181069765962334087653116150753550187185994932488,1034939118803395951561929772135916722007978435965274751635597046399131120835050195079563583763,4098610312153404884114184870328176287316480038419201763746691392324363827080864021,23079514165635309617396074284712835553346363191335061839906189349217608093747685189420769089296212443207725815908750473237546687592440099,110354703344505121833757359745663355884479228191013,30923247796990458264684520943461552024059913388997368555937554753355096362,4090934540806462220757993021839129317779691515185280658780621631493058952723702060,5124713645955437737777627456638342951541133784854597972201216374645923467764886675277650709967475861536819639108791443771,28052081005175229034246486114265694617284252568581225310417162280072651070,5124681604770155911011071180163714916002261027728831461080118051881280191435884784723075538933208683890270133587578200397,15420908476379544778535733240454904779780794124254229037618530997630678429048146465639200947970391,69453588510943372952316743150197248155878738340950016712703192881997355992013069579730418131116597759]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 384349727908809715512567991038005944973777483551354797791930423290251999876446687335728477681999519951372163715902925798919299438433086914462730463523783748493865852942552959421808898438902019192224211539465691237945216244768582787538166062095809190381558050320609768107971134364919505087533254855038983042368156661521501464370120102279531201148124329023706605171755118125049460062166770425526588003486392680413930799946422156314052717583223195441514514247405393032672936398493119035059281666871726389194649831458920409808368964892764512291633406116204376360534956122091965516420762573891879659054681404332934637648800380932211747077479352054120335659038427037097421181385892060718729305292204307015693107851792948061280720873073492614302823733005475267781615717333723968419833491613336076936578426666339170250915487047184205761901191869655293646132137447592154981010507166447778912649922701218881384343713741189195840975914223845771456988334672098694439325790220858459788695593598582088593171527451980165466953783515799840420602873380295085449032309144257755223009046240765291955097586412090133040352087709744544305279134929189844483104363198412402176330042562197346647046110616759810570238973381901900120560547654977485021587235006924602571310675145651092160299470882718057714839092399322516104545684326660724701383552613703809444605673496747591282623409395660189069545890413727952150951255051093339929575190525991568776223311299972518920502668942126036244259443343137448320011510379928052601144110906325945396447126616734573155596218794311965125469870585103517287320887005850501212258268638024433654614034955094833769927696050886579802351775424308433654584644408021891846095141769251315291545378381197632159565534218519494522840330415854294274456303519394476699418119981614079366864370064454365234700485901810811975763592535692346365860828251211897946908742154159094528331544974063759519384820585210010684670064120394371939918782366136536017619212234069517878831323410066770541114230423295917179141476102693138163100199789532079192588150476055757158543524576066463786967270030954745416799607563021059902717821248032446052082990890021882979335572425252944332645519015452599410429204949901103121114612408493373529824033567826486468670459531766447148357871064973281914706059477738908031147850457188469544139682863690585553353258918893631650759548510114347734646565950655589719335697609962392992318660620373875768079621305090294120618980731856553078627336374415910232674413029168350903386465542829272978784052495446632477944200715288395749319120577622457353941724757409403496968184086252172006181507429215105970106983367655467650127001551957948180037629230307808772826408822702268355657912278352018946329401397890799126453882783225130938572679343993501808790856030107178968933685762279993106340717842909611455343467179865446463347288939175827154001684388222097508766282955968518416820344748478683506461514889645480229749518644478744382190071330158274458790216630775883836960599196227490622619943996747446673127745381815477844574710351150134982093468659255033450283191655722087331493827821205567002655853589142488817447760209487513094182274723066654182035218039756904801172626710584362683912758019737079545397)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8478221253777267206093352435326812519028166301385500086999901474690884055134783384016386317722144,921584598894499080551413397543375315951905485439753527695280841317,100622011561272323177813163867435533118064425431245283840284014155483926725125050841512990088934564602,16956149074897213139740081464717279075663885908338507731351898152942824866287822627173415133815554,824295518709942876446424289302526609089104357780391153816239800477932736079778299408985798522490346120006,6752628889271852003104906867108558443980563407792359094513386959385091280814623953710297392183142025162499064,51026388891323154851945290148016733712269490925477500158256126,28050395789628903723813919766103666831553579814788057455380687403358462975]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 826857288903651161768037671019488757536021176319801432145152907171489933484956694704006573774851619985602364858919567589772320653438726882219775496926720146151624553657368010367241903763836596504180290266710302918889800982128893245651478935618445298692796469785598386981633766956188653133320515312503679139495404214231549220742210867278555727982488410191244366902776415764943315891085275819176510729141225927244085384820230900704479566052933148863827360648619673290791011564891773682975592508398909975987610250070594562628379469798051583913477746429713563434886939371760406940835558592002801792803876811323862238808552984065393588123153007835304631137557993946979703116850989120891936063651759899346255596627249794568311730580539224443578891405668326663497304990256327940305264778495019638933633246931445509326073371404955764875991557062017835913233982149161103407853472954362763995045739424332483787429747639507462287677172088309936219187606685610045612803232659136964415054503264198654539191410234247379890256266926708286879755164354211611111683217387460126707608491730129162920642046998315721683170204841008636424016271983490339718828806084605671669160044675729486658008322984165975083442242182703840139316656280177405139231702705759553434978137402600052391981085844494704648172352060080479246435876146954419479985757290542176527615348574238364870724317092984885697606323543750784944924136397298870084528820996818006269783383638630638120705244911660851234395420524501083314643509261923577102989442245422548997691422060293415564575451131163099054570348848323156403378775016525798100989639477037438975789338160671756408753750178512252421661979938939630644290317005948997058147035507805861335485391300871908967916619938109260216946404969154423788420167590326353399862268626346769901252478094395168277255728846998082972197970116568392542903740105833714539329762071918240989875718765301145676468647378728441798041862251247260420824096731320547073140382869208312073560671163776728555193611239261571559330812856683740576342377374168198811351913373174617727749231022748454560605114758139556632538837567965097337904766833446551212190476185377721403344168795181855319808695343196995242704281413291740090768665231843940721507254163453391110985195061874677225898885284085571123902809260059083071962495146715139559558743893364839317795509050253347640017980968442779607975826269087422374311191227210619785777538566058199768003844027807169408813750499434279662694606204030264708097014521179634479293502831995416135262167253418068551889561032506434646487682602655205457271664871123765931446546096109851440072985505252298580731504090855980602641163346843012821021297336839414451182516885680422579493368443383698863844059460826991736287354936191616968089956274)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [12282960395663125387916645979911564101326076672986262598649359132758122751680784553583650973787241,1496454774608204464511978438566686694120649229806684705997785888040042,170161792854836449482503426709183734891,307103758792420780135457900,229788842308639979305532676570463236799751104723729478777808395776018792686706,1383022527774170949955858911482713667019891,252666310591954188641012907461221058023933275869359609295666150688468870223525130028885234,412537369988975387016357692390441806230817934353351406930589673980752057083240,851498926744953369911616553703268657687073234304895372193075858433102007907699105482334235727196054928550953052858345127580736966723217709870840936155686271,829425898587217866230428185337499953485845796376169266578950759835,12282960395663125387916645427731404916736082283991875585066426195550884944388025847838338424350111,760345506196178255317212481370241746955535020714108321,19311102254584505124714181668840868,55659861753552707794215994692938489701233693551314610005614956766439450025,6752628889272019060428807320930305642500340535803162883902196791915146994543712932632537243418115887249597935,92816461004877634754087838947492289977173240980982,11749281442644269634519091919478735076337589235949624929731746032079936583534308353115413240980983,1548867524879739614124353405497594982088938518038716735160035142879341789427421886022134612654297329439707350318838165896633413930380745512494591]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 540939438922524461736376019930733612431232292508090106110633531446842373296872482711418681176970436399707242461807186945817850137401437174260452663055619836257237625924469524184507355342637792917243018433811203283533359407777804831165104595745265737480671760830623501661087590050855735810843917238293309450670913869204737892172400419447445614332687061840888153231357734259013847953570240104177155998492569801449311147215575144292984531433740436310134709651520723287675196264601010091993634046238749924908169939582261143864324843429319617450913495264507242076182918136679760889533479578826345823792715371343286565618531838517075336036797958725260310188636965005671824057223110664069859045145703071523035335068277477804320417805358836829366166487777560340173157066773510481951659037021022730568312390926248839280523771549752411706062077873513378034318433447264435291925935641762905830348234108404313470983754710904141001843479102459843800350102437928499343681984135231440743909244178671875279019604175180753980633391201472322059665135526887188711004875871509816720819098856281933278723613266986106551036406736563226942075886266418268616991956948810308575619081878887079039683935327852185925242860272065459043396921620469635384645122131876220955370606077826740900813670560930133779317660513030887135501631236321320670625734016036321171290190235339232151785745883113226165503084172168327218362808689519485598357370475900044582252705679499019039202100950204506392341121740413736711996200528326786829996240390958313203760593647346554660922983835144127443019481332021312372578341049067931244968324108417884906777143416436473095523367214304384012865860055687225033242593779846300774820791010103796144799612160141004334417761421838015615720517092552353924441203628465817481398775895120510881179499676885567113377502495285708421892192824113029433315838311909351373326070686814320489985116470188340963457808335382545269332050892232435805728878826161180579270175555731648833661213750133825031108844200153010872156903706006625376437681216203804080584612620795714285804209888749541069304288643946044172207184566875895426840940542773845753658791982433763401740727685840528180304836969853648231253544236299779947188555675635369751245821643561090938207174969654344222949069978281965789049401281736800323594014799757915244897538033537591790037580822030539463643013464234038210120520961631621706625954364032210894425980321691704894774791309482276809711773006278053146493176732380080494536290285247297833744500468276873041442464603555648813960683437646971576683830817006371007785573282048115992158132388922537092374615506911663357805625666914140127497818898835141694432123896748222767464713471152630576443274989426139008202094659011581522294001615611388219805002653079160709094378134495074479182292235807396259169056)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [126335341539601336092604645566437716129306694472919661978066711589965874063126790146205426,52790892414577162175742260520430475244184523623371377122221065510440118003,7549614452125458113257206425176555125724812458239213681583343339513614,15421794641440101289138437906912060002625834553337901921253529065966688172372199221011,126335341539601336092604645566437716129306694472919661979608174719843401015346781243942677,417988692521355306466700806736755205475531632437133972039165650714,307103758792420780135458588,1034939117892488260351348156743440873943696309144116566016783924073573617384244153480256792371,76336962641627749184834677840046066597815693739342038594692916,4660951427059959779742557478598154611376912464858236549303017129555235924960257178404699630778802050410063811,1383049778895324682196425008310333806487493,764297023351858658369140839646382153248023702573197628173488584904590896282139155053731350369836595875303833157257781094713192427260236717769243155230730239]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 407022481813523537393040197313584582291148304557502069584874639948697400140165828045335594624572296199242543712546821754494673487891634597693730251842245224099002818747281397834933034044983200327876345562129177513781491299645583012544713957524352606808159080889769032951216176826479524138655572665769131352106994060457352276168418062894997238332391075894862513574441130205673049016679572365782079218695885483648075788605296988640256084375535939714284966343536673279433725679489829344071454298290853678846731727474023102345233256309451384588240189651536362883169629186165647089422395941023399778593387862661355581625648276393346924994468163887770575445986175392141722779116071450696119779736068221570794370657616509551925069915263678539052852738064308521851904381569280042996700979294489871621412447480941666597880338932627985953333977950461455168507737392082798399584939698943627168727304469362196647462433243770498786919761615055457120220268770334706407052161004768811155618407273564468105122337801347975614907932682845654975786230961295850023292991040711185937864709938500463486802330380023439476953542418799880153366980747650784780939624837289262700176079883474467959302652321725005630244880907873882793299657570047384520032623072937392778138055397306808794731264665450638330405260739940860002598979663725213384833020903333844718824390830498629461735106165926966926827956679200776804087461005040348248568876716748360578597409118262198974447654060343308682541761911947596087437125652856988458482334546479203530238506681469327326941989550661959482960759207137980314466500813298431040309202105399184937682055034892586608751705217525331637304736408526685539176192753378656971859111817305910977429630269259672741332289827771150552928512284949807713931103720889379520216539575786075346115805557132686290349450583905501200961591751293793079154229542634667793838523225757259652732901176268767826897247378472816262827623307846919844335242159782205278347998036368573799101030569782615060936807400232971808298924914626734487491110490252838778318121960549898625058026155690940614246202528366373249107103012312700682254089702374013046492577600947247807339881345844307957461080275773939767620106989414491497328620027375184634523052610921238147904744904432771233745562791498733941167052499666708285910272064337135464002104956618572233940830224796374942020047723311888971554210883094577086872708966525133703868454135323741693407831261830014692938588509742937934588929091849623067872136447765160909953496737507104909676940651670597119780852785620559575259803737905407125752524281812201051549043797494723749956889276970667484048806468718453792330441911406479581388569487899710008891794872099788412768147281607635732944125338985307127777137408025155675041747190816071898369628774091681634455533)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [92816549630694336121144476468976583563630072637507,20608641630756975307936956538169419,126335341539601336092604645566437716129307425669796791532572995786288875316083653517355264,126335341539601336092604645566437716129306694472919661978634619058868120834997313182214403,126335341539610383343670429289970809807580115773061485459866822750587559345462258576763163,307103758792420780135459102,760325041827773559182629497257070118904075839764441519,126335341539601336092604645566437716129306694472919661978228970866795087426518368156494322,75759287204081562534197274991577888140397478433525459991962498702075980219206528355112042148636932206437106723327]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 286101854852595966109078493495040057819411603870668218656487000131150681740149609433797385129514002659288008681431355016171112441016818284248663166356205812522371417921451933115957907259087857115238728114556432208171272005909031752088628973985608822965381228140967196216073273371471519027787280416849618152703808710938797439848652497534578337329625633182463235749039071794454438217297542961656535420680371242645337910594715275346639157234072791554060677939550966746123665487794385812764526847071085295282116114105870305058146257205807836016157351196417687776992687383794372853777190584392324214376148852535787226402192445573078273839298318808321074156050332095078810990240792136504341542210547872451340914043801862662116463789281058047636261790494220662536567160500092247920870301238231094296135632010928044251291217277570161877898360227043601968510055274606497748535284692143607687838412585813613563225824856669239951560087591116953138477918068102935473426613922439276491506489102240776056763907657572859897171170409963244051336297467779081430771855494508839693860073885289877271642079631827967190756733334880789131313288007560222635782928586248917267920271254697056542804908832729874451389713964903438040708646623140634380465977407050390488571984719701939130475704609202473422822242472856035009204577210857021925759673483932493161719212160153074751416162874272538645254745454237189267917739282577539475268735884703370824575845306686693498116010106683982790659289586882420949905682637927459025023278118640355773132163735285171305942366297756117563336981300428497562487495749613291781681632772973703730239761429702809566025762857206569434223667711885869697572128016548965713557817642224921446799135918540625959042380612488840637328435060253928441586778555052469744057011746589108106194463575605584949478152113506884403435508215217927988560216611215569212908029948155370947709980740217977990594686169979117513353553680672939231480394986050649933398323478354418449778610163541137539848693419967817951931307682244859427183035418837851167268667408019569771017517162598636942579071838884156653326644112559208626074900630859887535918446644291513253840363203255143168017518001272857995768807659283966916181620346188167905791670070675476669593479852241078877304060974906950745237547595759043914516048020438421727691114635535727696029414096644215016455502650789716456283079703557998194821790657381651804239960913138241091598305886934176712737509322387321307115011191688788666284267312423531964562455383452479844657818913974847684984435607161469681945374159537616517813000566725647363533417407290817298891647804884151145505300572093637146821013407444612400073649489145600184830984196555211012157233604883746333122243927433207543564279951726029015743923641425009)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1882543288761397243925998293811462103474543572201036760686205525338664417846471575]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 408 s13 10752 (Replay.Compact.unpack 408 10752 930162543931331370823274550651518036005159598594569423942769319635634598786491975954979610893816451660891282425899884760694914619090394387752184766795812718786779955823008818391438835625331169645397637745839042888769713356514209034559677589064959397223326644986147618161622766311569971644517960577791368385124627949310064568209541493233064022765543964642213657221097656056105446544898273451714583297045681442008273732515943495833377953153114158144963779178486975575559103197374237473220234178115771520295686335469464993352670277590063655557429628199771218243866833239652497311664787240673458317844000845730846906478132648859237512637273458376765239568054157968915512594307889910527978125150108211299887699079436985150723115244162403314820487352682255586389003523288040820864766348805418318830463382909929931593501109644172757695418458450668337698677411008688278263523666665785213062442215489214475976590973689175761072908690672295723410746744587537227328307889088057512552018555781222545955047420044863875815816697287082103261556210849179234540916822164813026243198604960650008133839820893276462314172103403519077790039030784593080805618960406352605414624947372669155901558234253746995767457321353503720841007160963956940830424431696329199116040538349164952973228297958604693223718345877762409142562299771451376145116877518475001500958773660927821841338111134481292013307895883331904520075643888772369330425816449210081609680641042830762165908645153341319672326336240363992179964925487737314905376875397153265028694998662369255857832860062260316009244132236083337228754909072305879523656455786760103613489961649026904740099847498687231307328941762377706193632109757139043994198083804486577347627843330508813927034880826134548670400274584072589158753594723682515133535550425182068230412787929185175146803473611270861143937976885774513567120281489727515608319700489062530421675926637270710608463527526580794158616868970815837162927183855074539244786914912858656131801741965876866507944586908729846085852788339134060840159376421812693011225010562723565106015014563630512954812964063355283334509970542218335364159065641571618477767021655015995723233599737939943019470448705020583423202701167674871982793832545035760901808556416579404548)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300090599845865852269834756221577796392198365280332392169480 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))) 11159
  rw [show get s14 11159 = 32566525313674753300090599845865852269834756221577796392198365280332392169480 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300090599845865852269834756221577796392198365280332392169480)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b27 : f 27 = true)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b52 : f 52 = true)
    (b56 : f 56 = true)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300090599845865852269834756221577796392198365280332392169480 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300090599845865852269834756221577796392198365280332392169480 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=55 ∨ z.val=72 ∨ z.val=99 ∨ z.val=105 ∨ z.val=113 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b27,b36,b49,b52,b56,b61,b63,b65,b76,b77,b86,b91,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have b56 : total t p u 56 = true := by
    have eq : total t p u 56 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j8.mpr trivial)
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
