import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 72018749874179)))) (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39033669476355))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535)) (.fork (leaf 4260103) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 653673446877058986333161201668))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 653673446877058986332691415044) (leaf 653673446876986924340606976004)) (.fork (leaf 18143619719177) (.fork (leaf 4227337) (leaf 4342025)))) (.fork (.fork (leaf 4374793) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958600925356526526474)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 18143082815497) (.fork (leaf 44532435656713) (leaf 673482905652448238364382035976))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15, 23, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533)))) (.fork (.fork (leaf 4227349) (leaf 4276501)) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 47830433718279))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 26, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 84114854322197) (.fork (leaf 48929945329673) (leaf 84118612418581)))) (.fork (.fork (leaf 48930482233353) (.fork (leaf 84114854322185) (leaf 84116465000473))) (.fork (leaf 84118612484121) (.fork (leaf 84118612418569) (leaf 35737953378329))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [3, 27, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 44, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 44, 76] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 85214231765019) (leaf 85216110813211)) (.fork (leaf 85218258296859) (.fork (leaf 85216110829595) (leaf 85218258313243)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 18143888236557) (leaf 33537319477275)))) (.fork (.fork (leaf 51129505521691) (.fork (leaf 51129237069845) (leaf 18144022454295))) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 34636696870927))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 30] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 18143888220177) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293649) (.fork (leaf 713101823203226734181090525200) (leaf 713101823203226734181224742928))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (.fork (leaf 4260129) (leaf 4292897)))) (.fork (.fork (leaf 4325665) (.fork (leaf 4342049) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4358437)) (.fork (leaf 4374821) (.fork (leaf 30239724216359) (leaf 25841275035655))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 727958917284696619459446849542) (.fork (leaf 727958917284660587363893002246) (leaf 31339772715047))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358439))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4358443))) (.fork (leaf 4374827) (.fork (leaf 95110776053797) (leaf 95111849812011))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4374829)))) (.fork (.fork (leaf 25841409253391) (.fork (leaf 96210421899303) (leaf 61027123585067))) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 96214716899367))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 55, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61027123585039) (leaf 96214717030447)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (leaf 63225610018867) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276531) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 34638441930775) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 65424633258023))) (.fork (leaf 65425170161703) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 35738356228151) (.fork (leaf 66528439902263) (leaf 4210999)))) (.fork (.fork (leaf 4358455) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 66524279136309) (leaf 35737953558569))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 70926620696633)))) (.fork (.fork (leaf 34638576115739) (leaf 34638576050203)) (.fork (leaf 67624193450011) (.fork (leaf 32439015923739) (leaf 67623924949019))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956063)))) (.fork (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326)) (.fork (leaf 4211007) (.fork (leaf 4292927) (leaf 4358463))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35738356260897) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4227397))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243781) (leaf 4309317)) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 47834057990151)))) (.fork (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 58829979623499))) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4211019))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 45, 53] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 61028197556239))) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 55, 7] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 62127843434513)))) (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 831958574674898568059919335440) (.fork (leaf 4342097) (leaf 48934106603603))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 66528305946709) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815667870933741150711365654) (.fork (leaf 66528440164439) (leaf 4211031))) (.fork (leaf 4342103) (.fork (leaf 66526426882133) (leaf 66526963769431))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 34, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 66526426865689) (.fork (leaf 851768032564776548909739212824) (leaf 4260185)))) (.fork (.fork (leaf 4342105) (leaf 4391257)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817037) (.fork (leaf 68725718605901) (leaf 68725987057749)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 68725718556701))) (.fork (leaf 68725718491165) (.fork (leaf 53332690051105) (leaf 53332555800657))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332555800609) (leaf 70925010280481)) (.fork (leaf 4366867) (.fork (leaf 124801751228515) (leaf 124801348558915)))) (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 124802288148579) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 64328209031237) (leaf 55531981545509))) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 61029942616163))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65427989127267) (leaf 61029808365607)) (.fork (leaf 65427854876711) (.fork (leaf 66528037642343) (leaf 62129454243881)))) (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227497) (.fork (leaf 66527500738601) (leaf 66528037642281))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 891386950115555052973120356392) (leaf 70926621089897)) (.fork (leaf 4391273) (.fork (leaf 67627415068771) (leaf 61030076801099)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 58830516477995))) (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 68727060930605))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 62129856929871)))) (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 62129856700463))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 61030076637231) (leaf 906244044492244896076461097006)) (.fork (leaf 70927023743087) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4309359) (.fork (leaf 4358511) (leaf 62129856913489))) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555315) (.fork (leaf 67627952005219) (leaf 65428660183091)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 68727597867123))) (.fork (leaf 66528306159669) (.fork (leaf 68727329415221) (leaf 68727597867109))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 70926889590901))) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69827109511255))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 926053502972486242928262037558) (leaf 4358519)))) (.fork (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 66528306077753))) (.fork (leaf 70926620893241) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 44, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (leaf 137997233135739) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391293) (leaf 69827243663423)) (.fork (leaf 4235779) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 70927023743041) (leaf 70926889590897))) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525313))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)))) (.fork (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221))) (.fork (leaf 4505989) (.fork (leaf 4538757) (leaf 91818415939715))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 84122371432583) (leaf 92918464454791))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 88520954880137) (leaf 101716168220809)))) (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 76, 84, 92] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95118293082253) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 101716973527189) (leaf 87421443301511))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)) (.fork (leaf 119311441272983) (.fork (leaf 4456855) (leaf 1010224360840251973481186525208)))) (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115288539289) (leaf 4424089)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 102815008776219) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 93, 13] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 88521357615255)) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 106113677910169)))) (.fork (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 106113677893785))) (.fork (leaf 123705863938201) (.fork (leaf 123705863938193) (leaf 106113677861009))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4506023))) (.fork (leaf 128104447402121) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (leaf 95119232573485) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (leaf 97318390046765) (.fork (leaf 103915460010029) (leaf 95118829920301))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915459813421) (leaf 105015105872015)) (.fork (leaf 105015105871919) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (.fork (leaf 106114751766673) (leaf 102816485367859))) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4407731) (leaf 99516876496949))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 25] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 90 [82, 74, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 106115288703145) (leaf 106115288703129))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101716973658265) (leaf 106115288604825)) (.fork (leaf 138001528610971) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 103915996946589))) (.fork (leaf 140200686117051) (.fork (leaf 140200686117039) (leaf 140200686117023))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304358510783) (leaf 141300197744829)) (.fork (leaf 106115288670369) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 88, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4587973)))) (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4587975) (.fork (leaf 114912455614661) (leaf 128106595147973))) (.fork (leaf 110514274869385) (.fork (leaf 128107668906183) (leaf 128107132035269))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 114912455598217) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 123709622460617) (.fork (leaf 4424137) (leaf 4456905))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4506059) (leaf 4587979))) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 140203773386959) (leaf 4407759)))) (.fork (.fork (leaf 4587983) (leaf 123709085573321)) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085524113))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 111, 119, 127] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4440531)) (.fork (leaf 4522451) (.fork (leaf 134705007206597) (leaf 121510330671253)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629216065251710269030484) (leaf 1158778375661147563935220793428))) (.fork (leaf 123709890961621) (.fork (leaf 4473301) (leaf 4587989))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 118211661586583) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163730740281207899548793618518) (leaf 140204310257879)))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 119311441666201))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 99, 75] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 111, 123, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 119311307448473) (.fork (leaf 123709622395033) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 122610245001371))) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890928797))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4587997) (leaf 140202833862875)))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 140202833862863) (.fork (leaf 140202833862815) (leaf 140202699612367))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 103, 127] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699514015)) (.fork (leaf 141304358772959) (.fork (leaf 123710025212121) (leaf 123710025212113)))) (.fork (.fork (leaf 141302345490653) (.fork (leaf 141302345474265) (leaf 123709890896033))) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [103, 127, 79] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 128108474425541) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 135805190037671))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127008828350631) (leaf 128108608430249)) (.fork (leaf 128108474212521) (.fork (leaf 131407411962059) (leaf 138004481728715)))) (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 4530727))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [127, 103, 87] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 134706483716307) (leaf 134706483716275)) (.fork (leaf 1238016210762704572061983342708) (.fork (leaf 4473333) (leaf 4497955)))) (.fork (.fork (leaf 140204713140467) (.fork (leaf 140204713140459) (leaf 140204713140347))) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791611))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 121] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 127, 61] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 141304358985919)))) (.fork (.fork (leaf 140204578693311) (leaf 1262776220732490710621275799678)) (.fork (leaf 4432411) (.fork (leaf 141304359002337) (leaf 141304358772929))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304224555201) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033)))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 19 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1794139))) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1957999) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 56 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 59 (by decide)),⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 62 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 96217535471641) (.fork (leaf 98416558759961) (leaf 99516070404121)))) (.fork (.fork (leaf 137998977949721) (.fork (leaf 138000722780211) (leaf 118209647403061))) (.fork (leaf 138000856997941) (.fork (leaf 138003138699351) (leaf 9663807499))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 22 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 24 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 24 60 (by decide)),(uniqueC h sub rfl (by decide) 25 42 (by decide))⟩⟩,⟨(uniqueC h sub rfl (by decide) 25 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 9664815120) (leaf 11274616843)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 12885426187) (leaf 12886040640))) (.fork (leaf 548875) (.fork (leaf 13422362635) (leaf 13422911560))))) :=
  ⟨⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 19 0 (by decide))⟩,⟨(jointC h 4 0 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 26 0 (by decide)),⟨(jointC h 4 0 31 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩,⟨(jointC h 4 0 32 0 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 14362001419) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 9866182672) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776))))) :=
  ⟨⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),⟨(jointC h 4 0 42 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 109960827043856)))) (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 131951059927056) (.fork (leaf 11275493416) (leaf 11678146606))))) :=
  ⟨⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩,⟨(jointC h 7 0 31 0 (by decide)),⟨(jointC h 7 0 32 0 (by decide)),(jointC h 7 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 13422977096) (leaf 13825630286)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11678277678))))) :=
  ⟨⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 41 0 (by decide)),⟨(jointC h 8 1 42 0 (by decide)),(jointC h 8 1 55 0 (by decide))⟩⟩,⟨(jointC h 16 0 19 0 (by decide)),⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 12080021539) (leaf 12214255651)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 548899)))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))))) :=
  ⟨⟨⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 0 26 0 (by decide))⟩,⟨(jointC h 16 0 31 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 105564391079976) (.fork (leaf 11274838056) (leaf 109962437656616))) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))))) :=
  ⟨⟨⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩,⟨(jointC h 19 0 22 0 (by decide)),⟨(jointC h 19 0 25 0 (by decide)),(jointC h 19 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 31 0 (by decide)),⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 35 0 (by decide))⟩⟩,⟨(jointC h 19 0 38 0 (by decide)),⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131952670539816) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) :=
  ⟨⟨⟨(jointC h 19 0 55 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩,⟨(jointC h 22 0 26 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 38 0 (by decide)),⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131953073193006) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 131953475846196))) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 13087719478))))) :=
  ⟨⟨⟨(jointC h 22 0 55 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 131953610063926)))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))))) :=
  ⟨⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 113263120072776) (leaf 116561655005256))))) :=
  ⟨⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 32 0 35 0 (by decide)),⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 0 41 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩,⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 131955220676686)))) (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2433035))))) :=
  ⟨⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩,⟨(endpointC h 4 0 7 0 (by decide)),⟨(endpointC h 4 1 7 0 (by decide)),(endpointC h 4 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))) (.fork (.fork (leaf 2727947) (.fork (leaf 3022859) (leaf 3022987))) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3285003))))) :=
  ⟨⟨⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 37 0 (by decide)),⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3678219)))) (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3793035) (.fork (leaf 3940363) (leaf 3940491))))) :=
  ⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩,⟨(endpointC h 4 1 19 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 31 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩,⟨(endpointC h 4 1 38 1 (by decide)),⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932512272) (leaf 20872036368)) (.fork (leaf 21543125008) (.fork (leaf 22348431376) (leaf 24764350480)))) (.fork (.fork (leaf 25569656848) (.fork (leaf 27448705040) (leaf 28522446864))) (.fork (leaf 28925100048) (.fork (leaf 29327753232) (leaf 30133059600))))) :=
  ⟨⟨⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 26 0 (by decide))⟩,⟨(endpointC h 7 0 31 0 (by decide)),⟨(endpointC h 7 0 37 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 61 0 (by decide)),⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩,⟨(endpointC h 7 0 22 1 (by decide)),⟨(endpointC h 7 0 25 1 (by decide)),(endpointC h 7 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30669930512) (leaf 31072583696)) (.fork (leaf 31475236880) (.fork (leaf 32280543248) (leaf 2236563)))) (.fork (.fork (leaf 2433171) (leaf 2629779)) (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299))))) :=
  ⟨⟨⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 38 1 (by decide))⟩,⟨(endpointC h 7 0 41 1 (by decide)),⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 8 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 31 0 (by decide))⟩,⟨(endpointC h 8 1 55 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3678355)))) (.fork (.fork (leaf 3743891) (.fork (leaf 3842195) (leaf 3858579))) (.fork (leaf 3940499) (.fork (leaf 2236451) (leaf 2236579))))) :=
  ⟨⟨⟨(endpointC h 8 1 7 1 (by decide)),(endpointC h 8 1 11 1 (by decide))⟩,⟨(endpointC h 8 1 22 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 35 1 (by decide)),⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 16 0 7 0 (by decide)),(endpointC h 16 1 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2465827) (.fork (leaf 2531363) (leaf 2629667)))) (.fork (.fork (leaf 2629795) (.fork (leaf 2727971) (leaf 3022883))) (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3121187))))) :=
  ⟨⟨⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩,⟨(endpointC h 16 0 21 0 (by decide)),⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 31 0 (by decide)),⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩,⟨(endpointC h 16 1 55 0 (by decide)),⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3121315) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635)))) (.fork (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3678243))) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3940515))))) :=
  ⟨⟨⟨(endpointC h 16 1 61 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 19 1 (by decide)),⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322096168) (leaf 19932708904)) (.fork (leaf 20201144360) (.fork (leaf 20872233000) (leaf 21543321640)))) (.fork (.fork (leaf 22348628008) (leaf 23019716648)) (.fork (leaf 24764547112) (.fork (leaf 25301418024) (leaf 25569853480))))) :=
  ⟨⟨⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩,⟨(endpointC h 19 0 21 0 (by decide)),⟨(endpointC h 19 0 26 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 42 0 (by decide))⟩,⟨(endpointC h 19 0 55 0 (by decide)),⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912030760) (leaf 27448901672)) (.fork (leaf 28925296680) (.fork (leaf 30133256232) (leaf 30670127144)))) (.fork (.fork (leaf 31072780328) (.fork (leaf 32280739880) (leaf 18322145326))) (.fork (leaf 19932758062) (.fork (leaf 20872282158) (leaf 21543370798))))) :=
  ⟨⟨⟨(endpointC h 19 0 7 1 (by decide)),(endpointC h 19 0 11 1 (by decide))⟩,⟨(endpointC h 19 0 22 1 (by decide)),⟨(endpointC h 19 0 31 1 (by decide)),(endpointC h 19 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 38 1 (by decide)),⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩⟩,⟨(endpointC h 22 0 19 0 (by decide)),⟨(endpointC h 22 0 26 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22348677166) (leaf 24764596270)) (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918)))) (.fork (.fork (leaf 27448950830) (leaf 28522692654)) (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 32280789038))))) :=
  ⟨⟨⟨(endpointC h 22 0 37 0 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 11 1 (by decide)),(endpointC h 22 0 19 1 (by decide))⟩,⟨(endpointC h 22 0 25 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 21543419956) (.fork (leaf 22348726324) (leaf 24764645428)))) (.fork (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076))) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548))))) :=
  ⟨⟨⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩,⟨(endpointC h 25 0 31 0 (by decide)),⟨(endpointC h 25 0 37 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩,⟨(endpointC h 25 0 19 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670225460) (leaf 32280838196)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 20201259062)))) (.fork (.fork (leaf 21543436342) (leaf 22348742710)) (.fork (leaf 24764661814) (.fork (leaf 25301532726) (leaf 25569968182))))) :=
  ⟨⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 26 0 7 0 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 37 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912145462) (leaf 27449016374)) (.fork (leaf 28522758198) (.fork (leaf 28925411382) (leaf 30133370934)))) (.fork (.fork (leaf 30670241846) (.fork (leaf 32280854582) (leaf 18322292800))) (.fork (leaf 19932905536) (.fork (leaf 20738211904) (leaf 20872429632))))) :=
  ⟨⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 11 1 (by decide))⟩,⟨(endpointC h 26 0 19 1 (by decide)),⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 35 1 (by decide)),⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩,⟨(endpointC h 31 0 19 0 (by decide)),⟨(endpointC h 31 0 25 0 (by decide)),(endpointC h 31 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21543518272) (leaf 22348824640)) (.fork (leaf 24764743744) (.fork (leaf 25301614656) (leaf 25570050112)))) (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 27717533760) (.fork (leaf 28522840128) (leaf 28925493312))))) :=
  ⟨⟨⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 37 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩,⟨(endpointC h 31 0 13 1 (by decide)),⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 31072976960) (.fork (leaf 31475630144) (leaf 32280936512)))) (.fork (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091))) (.fork (leaf 2433219) (.fork (leaf 2629699) (leaf 2629827))))) :=
  ⟨⟨⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩,⟨(endpointC h 31 0 38 1 (by decide)),⟨(endpointC h 31 0 41 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),⟨(endpointC h 32 1 7 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨(endpointC h 32 1 19 0 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2728003) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3088451) (leaf 3121219)))) (.fork (.fork (leaf 3121347) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481795))))) :=
  ⟨⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 1 55 0 (by decide)),⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 0 61 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3530947) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3793091)))) (.fork (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 18322358344))) (.fork (leaf 19932971080) (.fork (leaf 20738277448) (leaf 21543583816))))) :=
  ⟨⟨⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩,⟨(endpointC h 32 1 31 1 (by decide)),⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 35 0 7 0 (by decide))⟩⟩,⟨(endpointC h 35 0 19 0 (by decide)),⟨(endpointC h 35 0 25 0 (by decide)),(endpointC h 35 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22348890184) (leaf 24764809288)) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 26912292936)))) (.fork (.fork (leaf 27449163848) (leaf 28522905672)) (.fork (leaf 28925558856) (.fork (leaf 30133518408) (leaf 31073042504))))) :=
  ⟨⟨⟨(endpointC h 35 0 37 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩,⟨(endpointC h 35 0 59 0 (by decide)),⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 11 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32281002056) (leaf 34294267976)) (.fork (leaf 18322407502) (.fork (leaf 19933020238) (leaf 20335673422)))) (.fork (.fork (leaf 20872544334) (.fork (leaf 21543632974) (leaf 22348939342))) (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 25570164814))))) :=
  ⟨⟨⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 62 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 26 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 37 0 (by decide))⟩⟩,⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 30133567566)))) (.fork (.fork (leaf 30670438478) (leaf 32281051214)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132))))) :=
  ⟨⟨⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 11 1 (by decide))⟩,⟨(endpointC h 38 0 19 1 (by decide)),⟨(endpointC h 38 0 22 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 35 1 (by decide)),(endpointC h 38 0 47 1 (by decide))⟩,⟨(endpointC h 41 0 7 0 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 27449262164) (.fork (leaf 28523003988) (leaf 28925657172)))) (.fork (.fork (leaf 30133616724) (.fork (leaf 18322473046) (leaf 21543698518))) (.fork (leaf 24764923990) (.fork (leaf 25570230358) (leaf 26912407638))))) :=
  ⟨⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 11 1 (by decide)),⟨(endpointC h 41 0 19 1 (by decide)),(endpointC h 41 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩,⟨(endpointC h 42 0 55 0 (by decide)),⟨(endpointC h 42 0 61 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 28523020374) (leaf 30133633110)) (.fork (leaf 18322686064) (.fork (leaf 19933298800) (leaf 20201734256)))) (.fork (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 20872822896))) (.fork (leaf 21543911536) (.fork (leaf 22349217904) (leaf 23959830640))))) :=
  ⟨⟨⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 19 0 (by decide)),(endpointC h 55 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 22 0 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 26 0 (by decide))⟩⟩,⟨(endpointC h 55 0 31 0 (by decide)),⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 49 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 27717927024)))) (.fork (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 30133846128))) (.fork (leaf 30670717040) (.fork (leaf 31476023408) (leaf 32281329776))))) :=
  ⟨⟨⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 11 1 (by decide)),(endpointC h 55 0 13 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 19 1 (by decide)),⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩⟩,⟨(endpointC h 55 0 35 1 (by decide)),⟨(endpointC h 55 0 41 1 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72018749857795)) (.fork (leaf 72020360470531) (.fork (leaf 72022507954179) (leaf 72018749874179)))) (.fork (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4374787) (leaf 4399639))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 648721082183211673325238550535)) (.fork (leaf 4260103) (.fork (leaf 13745036271623) (leaf 22541129293831)))) (.fork (.fork (leaf 22541666164743) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 653673446877058986333161201668))))))) (.fork (.fork (.fork (.fork (.fork (leaf 653673446877058986332691415044) (leaf 653673446876986924340606976004)) (.fork (leaf 18143619719177) (.fork (leaf 4227337) (leaf 4342025)))) (.fork (.fork (leaf 4374793) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))))) (.fork (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958600925356526526474)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 18143082815497) (.fork (leaf 44532435656713) (leaf 673482905652448238364382035976))))) (.fork (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 683387635040034771392100712452) (.fork (leaf 683387633859443150674689409028) (leaf 64327134912533)))) (.fork (.fork (leaf 4227349) (leaf 4276501)) (.fork (leaf 4325653) (.fork (leaf 4342037) (leaf 47830433718279))))) (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832446984199)) (.fork (leaf 84114854322197) (.fork (leaf 48929945329673) (leaf 84118612418581)))) (.fork (.fork (leaf 48930482233353) (.fork (leaf 84114854322185) (leaf 84116465000473))) (.fork (leaf 84118612484121) (.fork (leaf 84118612418569) (leaf 35737953378329)))))) (.fork (.fork (.fork (.fork (leaf 85214231765019) (leaf 85216110813211)) (.fork (leaf 85218258296859) (.fork (leaf 85216110829595) (leaf 85218258313243)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4374811)) (.fork (leaf 18143888236565) (.fork (leaf 18143888236557) (leaf 33537319477275)))) (.fork (.fork (leaf 51129505521691) (.fork (leaf 51129237069845) (leaf 18144022454295))) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 34636696870927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18144022437905) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 18143888220177) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 53330676293649) (.fork (leaf 713101823203226734181090525200) (leaf 713101823203226734181224742928))))) (.fork (.fork (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (.fork (leaf 4260129) (leaf 4292897)))) (.fork (.fork (leaf 4325665) (.fork (leaf 4342049) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29140078338053) (leaf 55528894341157)))) (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4358437)) (.fork (leaf 4374821) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 727958917284696619459446849542) (.fork (leaf 727958917284660587363893002246) (leaf 31339772715047))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4358439))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256)) (.fork (leaf 732911281978543928618877485064) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4358443))) (.fork (leaf 4374827) (.fork (leaf 95110776053797) (leaf 95111849812011)))))) (.fork (.fork (.fork (.fork (leaf 95111044505637) (leaf 95111849844781)) (.fork (leaf 95111044505613) (.fork (leaf 95115071070253) (leaf 95111849812005)))) (.fork (.fork (leaf 95110776004621) (leaf 95115071037477)) (.fork (leaf 95111849811981) (.fork (leaf 95115071168557) (leaf 95115071037453))))) (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4374829)))) (.fork (.fork (leaf 25841409253391) (.fork (leaf 96210421899303) (leaf 61027123585067))) (.fork (leaf 61027123585063) (.fork (leaf 61026049777679) (leaf 96214716899367))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61027123585039) (leaf 96214717030447)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)))) (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 26941189365801) (.fork (leaf 35737416622125) (leaf 26941189365777))))) (.fork (.fork (.fork (leaf 62125695688749) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 32439284441139))) (.fork (leaf 63225610018867) (.fork (leaf 757673105447744466510940487698) (leaf 31339772813363)))))) (.fork (.fork (.fork (.fork (leaf 4276531) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)))) (.fork (.fork (leaf 762625470141591779518863261732) (leaf 762625468075538427215415115796)) (.fork (leaf 762606125262424593148619816980) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 34638441930775) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 65424633258023))) (.fork (leaf 65425170161703) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835412069279418597398)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 35738356228151) (.fork (leaf 66528439902263) (leaf 4210999)))) (.fork (.fork (leaf 4358455) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 66524279136309) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 70926620696633)))) (.fork (.fork (leaf 34638576115739) (leaf 34638576050203)) (.fork (leaf 67624193450011) (.fork (leaf 32439015923739) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 35738222026797)) (.fork (leaf 33539064504365) (.fork (leaf 68723570860077) (leaf 35738221977645)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723570810925))) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956063)))) (.fork (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326)) (.fork (leaf 4211007) (.fork (leaf 4292927) (leaf 4358463))))) (.fork (.fork (.fork (leaf 35738356260897) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (leaf 792339658304644129070137147440) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430859288579)))) (.fork (.fork (leaf 54431396159491) (.fork (leaf 55531042086981) (leaf 46734412128261))) (.fork (leaf 802244386511814691661852196868) (.fork (leaf 51132995575877) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4309317)) (.fork (leaf 4342085) (.fork (leaf 4391237) (leaf 47834057990151)))) (.fork (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 58829979623499))) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4211019)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4342091) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))) (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245)))) (.fork (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 61028197556239))) (.fork (leaf 827006209981051255601953849358) (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)))))) (.fork (.fork (.fork (.fork (leaf 62129856716879) (leaf 4211023)) (.fork (leaf 62127843434573) (.fork (leaf 44535523155985) (leaf 62127843434513)))) (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 831958574674898568059919335440) (.fork (leaf 4342097) (leaf 48934106603603))))) (.fork (.fork (.fork (leaf 51133264076821) (leaf 48933972254741)) (.fork (leaf 66528305946709) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756404478836625424406)))) (.fork (.fork (leaf 846815667870933741150711365654) (.fork (leaf 66528440164439) (leaf 4211031))) (.fork (leaf 4342103) (.fork (leaf 66526426882133) (leaf 66526963769431))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 66526426865689) (.fork (leaf 851768032564776548909739212824) (leaf 4260185)))) (.fork (.fork (leaf 4342105) (leaf 4391257)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 52232909840411))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 53332555817037) (.fork (leaf 68725718605901) (leaf 68725987057749)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 68725718556701))) (.fork (leaf 68725718491165) (.fork (leaf 53332690051105) (leaf 53332555800657)))))) (.fork (.fork (.fork (.fork (leaf 53332555800609) (leaf 70925010280481)) (.fork (leaf 4366867) (.fork (leaf 124801751228515) (leaf 124801348558915)))) (.fork (.fork (leaf 124801751244899) (leaf 124802288115811)) (.fork (leaf 124802288148579) (.fork (leaf 876496006111077417330701516834) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4391267)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 64328209031237) (leaf 55531981545509))) (.fork (leaf 881482221023039860632889884708) (.fork (leaf 4243813) (leaf 61029942616163)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 61029808365607)) (.fork (leaf 65427854876711) (.fork (leaf 66528037642343) (leaf 62129454243881)))) (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227497) (.fork (leaf 66527500738601) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 891386950115555052973120356392) (leaf 70926621089897)) (.fork (leaf 4391273) (.fork (leaf 67627415068771) (leaf 61030076801099)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 58830516477995))) (.fork (leaf 62129722712109) (.fork (leaf 59930564993069) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 62129856929871)))) (.fork (.fork (leaf 62129856929839) (leaf 62129856897103)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 61030076637231) (leaf 906244044492244896076461097006)) (.fork (leaf 70927023743087) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4309359) (.fork (leaf 4358511) (leaf 62129856913489))) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 911196409186092210183895384112) (leaf 911196409186092210184163819568))))))) (.fork (.fork (.fork (.fork (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)) (.fork (leaf 911196409186092210184164016208) (.fork (leaf 4227441) (leaf 4260209)))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))))) (.fork (.fork (.fork (leaf 65428794531939) (leaf 67627817787491)) (.fork (leaf 64329148555315) (.fork (leaf 67627952005219) (leaf 65428660183091)))) (.fork (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 68727597867123))) (.fork (leaf 66528306159669) (.fork (leaf 68727329415221) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300533) (.fork (leaf 68727329169461) (leaf 70926889590901))) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 926053502972486242928262037558) (leaf 4358519)))) (.fork (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 66528306077753))) (.fork (leaf 70926620893241) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 69827377979483) (leaf 69827377979451)))) (.fork (.fork (leaf 137997233135739) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (leaf 137997098901619) (.fork (leaf 68727732002907) (leaf 68727732002875)))))) (.fork (.fork (.fork (.fork (leaf 137997098901611) (leaf 137997098901595)) (.fork (leaf 137997098901563) (.fork (leaf 940910596906454227163330347068) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4325757) (leaf 4358525))))) (.fork (.fork (.fork (leaf 4391293) (leaf 69827243663423)) (.fork (leaf 4235779) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023808577) (.fork (leaf 70927023743041) (leaf 70926889590897))) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 74225961426947) (.fork (leaf 955748349207967563039883952259) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 81922811273347) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)))) (.fork (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221))) (.fork (leaf 4505989) (.fork (leaf 4538757) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870)) (.fork (leaf 4407687) (.fork (leaf 84122371432583) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))) (.fork (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 92919001325701))) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (.fork (leaf 88520954880137) (leaf 101716168220809)))) (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062))) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 985452865374135659451705769998) (leaf 114912857825423)))))) (.fork (.fork (.fork (.fork (leaf 131405532487823) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 101716973527189) (leaf 87421443301511))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 1005271996146404660473263865878)) (.fork (leaf 119311441272983) (.fork (leaf 4456855) (leaf 1010224360840251973481186525208)))) (.fork (.fork (leaf 1010224360840251973481320742936) (.fork (leaf 1010224360840220446634527490072) (leaf 1010224360840251973481320841240))) (.fork (leaf 1010224359954776731096469012504) (.fork (leaf 1010214688548219814063071363096) (leaf 1010224360840251973481320841352)))))) (.fork (.fork (.fork (.fork (leaf 106115288539289) (leaf 4424089)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 102815008776219) (.fork (leaf 1015176725534081272640691126410) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 1020129090227928585098253926428) (leaf 88521357615255)) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 106113677910169)))) (.fork (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 106113677893785))) (.fork (leaf 123705863938201) (.fork (leaf 123705863938193) (leaf 106113677861009))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4506023))) (.fork (leaf 128104447402121) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 103915460059181)))) (.fork (.fork (leaf 95119232573485) (.fork (leaf 97318390243373) (leaf 103915728511021))) (.fork (leaf 97318390046765) (.fork (leaf 103915460010029) (leaf 95118829920301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915459813421) (leaf 105015105872015)) (.fork (leaf 105015105871919) (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)))) (.fork (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (.fork (leaf 1064685864255900868649226977326) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (.fork (leaf 106114751766673) (leaf 102816485367859))) (.fork (leaf 1074605100974805312646807699506) (.fork (leaf 4407731) (leaf 99516876496949)))))) (.fork (.fork (.fork (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))) (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 101716973658265) (leaf 106115288604825)) (.fork (leaf 138001528610971) (.fork (leaf 106115557187757) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 103915996946589))) (.fork (leaf 140200686117051) (.fork (leaf 140200686117039) (leaf 140200686117023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358510783) (leaf 141300197744829)) (.fork (leaf 106115288670369) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))) (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4596271) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))) (.fork (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4587973)))) (.fork (.fork (leaf 118211393167559) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 118210990497927) (leaf 127007083520135))))) (.fork (.fork (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)) (.fork (leaf 119311441666247) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4587975) (.fork (leaf 114912455614661) (leaf 128106595147973))) (.fork (leaf 110514274869385) (.fork (leaf 128107668906183) (leaf 128107132035269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912455598217) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)))) (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 123709622460617) (.fork (leaf 4424137) (leaf 4456905))))) (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 1134023806189555049689116655690)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4506059) (leaf 4587979))) (.fork (leaf 1143928535577245169356555534414) (.fork (leaf 1143928535577249675704961974350) (leaf 1143928535577249675705230409806)))))) (.fork (.fork (.fork (.fork (leaf 1143928535060736335292688089166) (leaf 1143923699357457876775989264462)) (.fork (leaf 1143928535577249675705230868558) (.fork (leaf 140203773386959) (leaf 4407759)))) (.fork (.fork (leaf 4587983) (leaf 123709085573321)) (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4440531)) (.fork (leaf 4522451) (.fork (leaf 134705007206597) (leaf 121510330671253)))) (.fork (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158785629216065251710269030484) (leaf 1158778375661147563935220793428))) (.fork (leaf 123709890961621) (.fork (leaf 4473301) (leaf 4587989))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118211661586583) (leaf 1163737993836125587323841855574)) (.fork (leaf 1163737994057491022557568221270) (.fork (leaf 1163730740281207899548793618518) (leaf 140204310257879)))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 119311307448473) (.fork (leaf 123709622395033) (leaf 122610379350171)))) (.fork (.fork (leaf 121510733373595) (.fork (leaf 138003542139035) (leaf 122610245001371))) (.fork (leaf 138003407790235) (.fork (leaf 123709890978005) (leaf 123709890928797)))))) (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4587997) (leaf 140202833862875)))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 140202833862863) (.fork (leaf 140202833862815) (leaf 140202699612367))))) (.fork (.fork (.fork (leaf 140202699579599) (leaf 140202699514015)) (.fork (leaf 141304358772959) (.fork (leaf 123710025212121) (leaf 123710025212113)))) (.fork (.fork (leaf 141302345490653) (.fork (leaf 141302345474265) (leaf 123709890896033))) (.fork (leaf 1188499817268446144018875940960) (.fork (leaf 1188499817268455151218130681952) (leaf 1188499817268455153417153937504))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))))) (.fork (.fork (.fork (leaf 127008828317795) (leaf 127008828055651)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 128108474425541) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 131407143526567) (leaf 135805190037671)))))) (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 128108608430249)) (.fork (leaf 128108474212521) (.fork (leaf 131407411962059) (leaf 138004481728715)))) (.fork (.fork (leaf 140203773485263) (leaf 140203773485231)) (.fork (leaf 140203773452463) (.fork (leaf 140203773255855) (leaf 4530727))))) (.fork (.fork (.fork (leaf 134706483716307) (leaf 134706483716275)) (.fork (leaf 1238016210762704572061983342708) (.fork (leaf 4473333) (leaf 4497955)))) (.fork (.fork (leaf 140204713140467) (.fork (leaf 140204713140459) (leaf 140204713140347))) (.fork (leaf 140204578857147) (.fork (leaf 140204578857083) (leaf 140204578791611)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578791547) (leaf 140204578660475)) (.fork (leaf 140204578398331) (.fork (leaf 4465183) (leaf 141304358985919)))) (.fork (.fork (leaf 140204578693311) (leaf 1262776220732490710621275799678)) (.fork (leaf 4432411) (.fork (leaf 141304359002337) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1237015))) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1318945)))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 1368103)) (.fork (leaf 1384489) (.fork (leaf 1400875) (leaf 1450033)))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1581121) (leaf 1613893))))) (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1794139))) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1957999) (leaf 1990771)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2039929) (.fork (leaf 2072701) (leaf 2089087))))) (.fork (.fork (.fork (leaf 2105473) (leaf 137998441078801)) (.fork (leaf 96217535471641) (.fork (leaf 98416558759961) (leaf 99516070404121)))) (.fork (.fork (leaf 137998977949721) (.fork (leaf 138000722780211) (leaf 118209647403061))) (.fork (leaf 138000856997941) (.fork (leaf 138003138699351) (leaf 9663807499)))))) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 11274616843)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 12885426187) (leaf 12886040640))) (.fork (leaf 548875) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 14362001419) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 9866182672) (leaf 9663963152))) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 95667175669776)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98965710602256) (leaf 100065222246416)) (.fork (leaf 105562780467216) (.fork (leaf 9664225296) (leaf 109960827043856)))) (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 131951059927056) (.fork (leaf 11275493416) (leaf 11678146606))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 13422977096) (leaf 13825630286)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 14362501206) (leaf 16107331696))) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12214255651)) (.fork (leaf 12885426211) (.fork (leaf 12886237248) (leaf 548899)))) (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331))))) (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))) (.fork (.fork (leaf 105564391079976) (.fork (leaf 11274838056) (leaf 109962437656616))) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 98967723868206)) (.fork (leaf 100067235512366) (.fork (leaf 105564793733166) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 117659421818926))))) (.fork (.fork (.fork (leaf 131953073193006) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 12080144436) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 131953475846196))) (.fork (leaf 105565330604086) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 131953610063926)))) (.fork (.fork (leaf 12885450816) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336))))) (.fork (.fork (.fork (leaf 117660629778496) (leaf 131954281152576)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 113263120072776) (leaf 116561655005256)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 131955220676686)))) (.fork (.fork (leaf 131955623329876) (leaf 131955757547606)) (.fork (leaf 2236427) (.fork (leaf 2236555) (leaf 2433035))))) (.fork (.fork (.fork (leaf 2433163) (leaf 2465803)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2629771)))) (.fork (.fork (leaf 2727947) (.fork (leaf 3022859) (leaf 3022987))) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3285003)))))) (.fork (.fork (.fork (.fork (leaf 3285131) (leaf 3350667)) (.fork (leaf 3481739) (.fork (leaf 3530891) (leaf 3678219)))) (.fork (.fork (leaf 3678347) (leaf 3743883)) (.fork (leaf 3793035) (.fork (leaf 3940363) (leaf 3940491))))) (.fork (.fork (.fork (leaf 19932512272) (leaf 20872036368)) (.fork (leaf 21543125008) (.fork (leaf 22348431376) (leaf 24764350480)))) (.fork (.fork (leaf 25569656848) (.fork (leaf 27448705040) (leaf 28522446864))) (.fork (leaf 28925100048) (.fork (leaf 29327753232) (leaf 30133059600))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30669930512) (leaf 31072583696)) (.fork (leaf 31475236880) (.fork (leaf 32280543248) (leaf 2236563)))) (.fork (.fork (leaf 2433171) (leaf 2629779)) (.fork (leaf 3022995) (.fork (leaf 3088531) (leaf 3121299))))) (.fork (.fork (.fork (leaf 3285139) (leaf 3350675)) (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3678355)))) (.fork (.fork (leaf 3743891) (.fork (leaf 3842195) (leaf 3858579))) (.fork (leaf 3940499) (.fork (leaf 2236451) (leaf 2236579)))))) (.fork (.fork (.fork (.fork (leaf 2433059) (leaf 2433187)) (.fork (leaf 2465827) (.fork (leaf 2531363) (leaf 2629667)))) (.fork (.fork (leaf 2629795) (.fork (leaf 2727971) (leaf 3022883))) (.fork (leaf 3023011) (.fork (leaf 3088419) (leaf 3121187))))) (.fork (.fork (.fork (leaf 3121315) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3481635)))) (.fork (.fork (leaf 3481763) (.fork (leaf 3530915) (leaf 3678243))) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3940515))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 18322096168) (leaf 19932708904)) (.fork (leaf 20201144360) (.fork (leaf 20872233000) (leaf 21543321640)))) (.fork (.fork (leaf 22348628008) (leaf 23019716648)) (.fork (leaf 24764547112) (.fork (leaf 25301418024) (leaf 25569853480))))) (.fork (.fork (.fork (leaf 26912030760) (leaf 27448901672)) (.fork (leaf 28925296680) (.fork (leaf 30133256232) (leaf 30670127144)))) (.fork (.fork (leaf 31072780328) (.fork (leaf 32280739880) (leaf 18322145326))) (.fork (leaf 19932758062) (.fork (leaf 20872282158) (leaf 21543370798)))))) (.fork (.fork (.fork (.fork (leaf 22348677166) (leaf 24764596270)) (.fork (leaf 25301467182) (.fork (leaf 25569902638) (leaf 26912079918)))) (.fork (.fork (leaf 27448950830) (leaf 28522692654)) (.fork (leaf 29327999022) (.fork (leaf 30133305390) (leaf 32280789038))))) (.fork (.fork (.fork (leaf 18322194484) (leaf 19932807220)) (.fork (leaf 21543419956) (.fork (leaf 22348726324) (leaf 24764645428)))) (.fork (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076))) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30133354548))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30670225460) (leaf 32280838196)) (.fork (leaf 18322210870) (.fork (leaf 19932823606) (leaf 20201259062)))) (.fork (.fork (leaf 21543436342) (leaf 22348742710)) (.fork (leaf 24764661814) (.fork (leaf 25301532726) (leaf 25569968182))))) (.fork (.fork (.fork (leaf 26912145462) (leaf 27449016374)) (.fork (leaf 28522758198) (.fork (leaf 28925411382) (leaf 30133370934)))) (.fork (.fork (leaf 30670241846) (.fork (leaf 32280854582) (leaf 18322292800))) (.fork (leaf 19932905536) (.fork (leaf 20738211904) (leaf 20872429632)))))) (.fork (.fork (.fork (.fork (leaf 21543518272) (leaf 22348824640)) (.fork (leaf 24764743744) (.fork (leaf 25301614656) (leaf 25570050112)))) (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 27717533760) (.fork (leaf 28522840128) (leaf 28925493312))))) (.fork (.fork (.fork (leaf 30133452864) (leaf 30670323776)) (.fork (leaf 31072976960) (.fork (leaf 31475630144) (leaf 32280936512)))) (.fork (.fork (leaf 2236483) (.fork (leaf 2236611) (leaf 2433091))) (.fork (leaf 2433219) (.fork (leaf 2629699) (leaf 2629827)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2728003) (leaf 3022915)) (.fork (leaf 3023043) (.fork (leaf 3088451) (leaf 3121219)))) (.fork (.fork (leaf 3121347) (leaf 3285059)) (.fork (leaf 3285187) (.fork (leaf 3350723) (leaf 3481795))))) (.fork (.fork (.fork (leaf 3530947) (leaf 3678275)) (.fork (leaf 3678403) (.fork (leaf 3743939) (leaf 3793091)))) (.fork (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 18322358344))) (.fork (leaf 19932971080) (.fork (leaf 20738277448) (leaf 21543583816)))))) (.fork (.fork (.fork (.fork (leaf 22348890184) (leaf 24764809288)) (.fork (leaf 25301680200) (.fork (leaf 25570115656) (leaf 26912292936)))) (.fork (.fork (leaf 27449163848) (leaf 28522905672)) (.fork (leaf 28925558856) (.fork (leaf 30133518408) (leaf 31073042504))))) (.fork (.fork (.fork (leaf 32281002056) (leaf 34294267976)) (.fork (leaf 18322407502) (.fork (leaf 19933020238) (leaf 20335673422)))) (.fork (.fork (leaf 20872544334) (.fork (leaf 21543632974) (leaf 22348939342))) (.fork (leaf 24764858446) (.fork (leaf 25301729358) (leaf 25570164814))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912342094) (leaf 27449213006)) (.fork (leaf 28522954830) (.fork (leaf 28925608014) (leaf 30133567566)))) (.fork (.fork (leaf 30670438478) (leaf 32281051214)) (.fork (leaf 18322456660) (.fork (leaf 19933069396) (leaf 21543682132))))) (.fork (.fork (.fork (leaf 24764907604) (leaf 26912391252)) (.fork (leaf 27449262164) (.fork (leaf 28523003988) (leaf 28925657172)))) (.fork (.fork (leaf 30133616724) (.fork (leaf 18322473046) (leaf 21543698518))) (.fork (leaf 24764923990) (.fork (leaf 25570230358) (leaf 26912407638)))))) (.fork (.fork (.fork (.fork (leaf 28523020374) (leaf 30133633110)) (.fork (leaf 18322686064) (.fork (leaf 19933298800) (leaf 20201734256)))) (.fork (.fork (leaf 20335951984) (.fork (leaf 20738605168) (leaf 20872822896))) (.fork (leaf 21543911536) (.fork (leaf 22349217904) (leaf 23959830640))))) (.fork (.fork (.fork (leaf 25302007920) (leaf 25570443376)) (.fork (leaf 26912620656) (.fork (leaf 27449491568) (leaf 27717927024)))) (.fork (.fork (leaf 28523233392) (.fork (leaf 28925886576) (leaf 30133846128))) (.fork (leaf 30670717040) (.fork (leaf 31476023408) (leaf 32281329776))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,244597423605445758851319034609527066626,1862084285640941804983915515910,249914984625692740376979467474434691079,149555675439302476629079998582422769679,25828090138671026999312,29858083935002714665165517558812692,249914984625695158228834904699001540633,15659842670925289361162544214577180,20690494333762205640413192758431778,204715715923834479875035254791665913921,25152079700950013291950002081042498,180786690887054981592196098807461843011,2795589178279578608743152335584827031729545696354209435727,43567507215594198805125342282715217,252573765135816230549585931142220648546,2069084283749178021665724448001423702397028,42512821916204311943080085215842415,38944762048520955777485351886524534,180786690887057399296261342489443831928,252573765106100831984798803976665862268,65041907921175605201674990179909239969990794612864,19180040270022906191279623248289334568771031171,32886730854116157514563312765433374896712696565895,244597423605445758850886686846007808138,2177945403340812686520137377560824216293518,22068687851214777970012097658523797,204715716399240931661029344854877540546,43567269502090665129625028923592901,28162508963178521280503316532817182788578866862597629616528803587205533894,17525824332698954829484502415053002,4753999269073820604872522731724,3169205089899514502266808701133,281811994949073091083036218040371122382,34400878286054996355003299541553361,139864740050,271180767299607057586199107654264819924,140940972246,145237709015,110339657945,249067055363634347733618906,281815159004971260743622292214492958940,252573765135816230549585931148931764445,271179793743935201530920368754601496798,24989711405599679413259709092335840,1677031144523731615779733004460815425343713,42269670743487100654289191162679523,244597423605445758851427121000583958756,2951377208353343733151826252005,129667010791,139865002216,149533528297,212692057483959033993285391561339703530,212692057414605377573633345066795798763,140938744044,129667797231,146311647472,142013272305,1287211731688800043706501192404475069912759643485245685,42918648374063510722972253082226935,159516447083345077272912675471578501368,3288099320137791868688260272377,3288099321908733349556975440122,3723878398533872701730916634877,1677031148742581720629928332301936687190271,3268289863133344097525284802816,26854801702185222375792807223038210,28337441763843861025028,2314078288610224768659475242361886428565774,26861107749602681131284,212692057929625910616795628322530791702,2206991148294064896001969964121238533673771585601999573272,162180745131974368052331511499049046301,149555675439298849851621154694898651422,212692057483959033993285395959386706207,3169281252668872079474821173537,230707273426358444120122624940199322490790618260768131443079437344405902364965,25962752021863400093072131648688423,25962752021863400093065534578921770,25962752094399687139706233443356971,19797345269583599251689457998795056,3624840776063483376198047174963,265862476112590165051119559366939250997,196739374185455023761037313553412002108,24016036828635119678110564402598206,33208048793643770974527,18255703873922563385206890509406537,24015571433298488652639064568369496,28162508963178521010769135563030043513043803312469446262991263422215524765,196735561181581219780415100482062913965,25963385963230428081709361955082670,1303850248014551428238186156331016344514335388985490336549244831769506082105377403033263444479]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 8968031973895816939134405962291361452926526083097445371251195481236914669546520642591050900203802887809793124211070936231176517522620170194456495781951155513204623056011094382371712858047590252112069536596426663243462027411513650779289029002694798607617465070117311416349184414465446854652152329367455750835854781029401591369859658524135352795838927728481721505229878484133055449926152394713160429137483238878835961652735438797102763288671120227735394542126661239121234261229497058366941527567740951908621105186240659321694060328287939880630508232309484627145532238760869184444425627439738378421272338444716236328060817455762965920608603510862999865843783253622751347015533139223491690545166191386092704979475065113665881222301655494244172611722829365626045596652686274923430998499218538013646207225784501544333920099715230314811874499893916893134653084799836063040164977233027345572219603000955747891885669163630372971148305404040278732548986945944692161695220053007709933970400001043874415197110097621159284023888954535001706778205479742918854215552173653979416437110521702879264948817650254579333697765487129118618885248409159560506716826123149906039310030188774110409401511692325143950308437368909664772448922369600151329372481457923140586457679894146645015973465331331303238699484135225102468936543732306782093138521127461505567234189921145749067031016735632568047554559470447002786014731555647083915160673774726150703230327877741529093774643162737406040982205445962853282225454552768116808145441238536715455585843232385847930945542345132044789033435548584147741607349829374329985032926483145333124524946984192772755643493549981799494672195767576943503731122746416352446955510497950181902917499164841344585398607989069268578602698428232535215751837638936982128370920296975712820167011781917781416384251572525552841213785033510236643389871802709510050610705069548201066823834489655520631508968506350722494962340902789176316444750726599340494233330993099069806463689929199772291646975226898551870256157154763225982081239687314556074578386939662795843998700758958482163081711228344887723918904624978708357366366911788545334012011432060399267880394073574792017271925690033503645284441285773250820635309153519386486530817795549544070042694020039460449327005249937488491145816524040168706688259954191059315191090295908088080391458375081025416184513869521654926221962852283995273218110276112793456732712273583210185566181164004260160627918819162190172089448662925600833946489620046466586677319004744218138495372442204370782992691298090288973078694170029124273443601026202910787987158460196964307953433778174688908083743678997501709980271063081414379629440476701166367512727999401704562092917137324033911211370907480758870541763712745352626295256877644975510663459949588515115109305907668532240920985361330442010837538720127866398898705377236290662561601571159538225906792824922685048541612593891000352451621000589102877797225962633286653730296665224532853020869134648804489086711597723753494344265920644917859916671344748470197185922654003208620099560412208978839969506858079824721262125988263003608062115268899091617271364241756461304920065576920406060545261917590808176863832033205999470517272172010891143443618195197421282358375332534691954296150)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [209004190203027195483829063202642501465242642108880671530757198480,265862476172014914599720371987679810193,26936109646286007343011323707789978,43162096766047774152942870219264667,34887626399937359663897861271524102,220668398865760987745790957904384791305,43242750948432238402841872903017227,290175404612295001343792087,271180037251692689122488069898568995800,271179793743935201531046476141237638105,30830530399284353119650688324735962,252567355894381476621443718037472711644,4199373111202938668743448073181,24649501524097846315717562941447858310058527234436405226619132961027773094787419935710,26349336804795580310872890765409731342243946794327556729636350533538789520894691021791,24892335135626062449589078501719829383363832592230515517743070927040088705439534322656,23435333466456765646359989158536746845185336520355644701957106653676824722817443861473,231768110669998566455643005753509157195086813090275499391068291757038775702410556180173794,211377857977195504655022071336081679253482424804933565666727108735336756205088336887845859,3723878398533908730527130325990,265862476172014914599720371986606068711,38944762048520955705410162441327593,4679299418722377842060973781617881187390432462636086212213614304335501944158268319291081533403084757098992619,138792768492,265862475835286759219624245176182510574,2911758290802637286683556647919,2341300877963929563555027474510490168103920,33103002166007272092614770647897074,4575694797429831507103958143989,38944454997077333360948870497735672,25962752089563983969351706162402299,69726994912659791738703456247119325172007085150374915932534822097157369294476344906252853249775670269,2911758289621937579575088452606,148459852799]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 16280171542526997796333929371211086959726229543746409978457633930978027822144992982776131547074147880299703180053708164033174535096291965419218625669053405239657273382731895857255592516423540363120226082208339428243395080988477658395594912022909517736384312223897824034858315259346510654935521200529660229621084922088138309506880147412036691860521658863682303177045241395766370119010417352781211631046337341182877012126959471250852169945771867052302322489502789524269431893048180596989452254685788043800037950397563823668880777642642009948441124335816988294894132814921763665989066795641472827229816661202999087394250392015704339500044630238401747103725843157631487913481781024687144903179007728656507627396141730355572574984024242283485177804772894975084178932261542299921796266374764244361872367539781700575700190246436089211368667636932564137666134315178809018803238624846071611072388094781054067862279391875237122613511931390696651924759243786410637604959183933577157272111251681442611814537362012588044233378439770965423455804896049501948547094021454250753963009395296309271667180367807932793006193054577416438994959845711246944393575572630530482778822887247507807211300279065889508224520481943934633901083532605279789974781899861604433946579101883603720366792812049513887302161439438497355339634547698855559970694870483532887170485540522626026471084497157477134862943498932219374023571389093503388692257176947903113546587070862074195749598330440987274571472986559118556122734238724356318446753113633860218843597278304870602435192989385630084418515838756264309561169637606545891465678375847270060184675754135666635509831146071716935931695590302467935121354779097676029378695947980480819612701067144196754836343333620340352323285506814950861684341746704606112909717335934700080753538392713240735235869938256236130443318234023732907001498814806869725767363162673500936819069466328129633882847521660959013868456066867779810071492571864677801633023014905634914683201466136377146438437801229468719197475088378295198030426307788056876291721428026171506679382521635356447006655184255815068728428975098380034400616918578047285886330434499711796371849278749091874420161283707245396164277997403475708769420235000546769796388448281503481890412008401810193861122106965241009111643884526741375712345116111819271820533000590943290413263761560039213775253166115377716528627713297656131439660028416504063979456568798109838235494444625617657967199506269835961151022784664360051670976368680379058650981479550894056390930605907628969159547092208847918751859472860570875872180204987050487606040619886636461636693499823765499883787684068424874472912324082297474465760970894986438432904848501166210600313887035367306489315635123708672789496916550127480643534189629088361093298760092217865623662967676153366006548926584800147819145143293519688881923866881219905771846423200549003707358430898478852858083512281239780788588448182498331183632399102023400440953178050208222069740471341772120930534782370180515445)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [25962682735907564155164629111149569,8511596057678733766261974611413166544838911982941871760444364049207715287356752244633125149643782,180786691213871151963536491380830639111,34887794776707811614253449079100427,25962752089563983807211123655054351,41657524977320113908159717963498964063937754141716,122047429718497046194311240301905140033911867413529,285803329997958016003047179914728379418,42594189297145527381072347183256604,4575714140242945341170752361510,2003742093607785341737357424209838968706092,244597423605431251298329449129104020525,44542568424457712653901311507502129,23447356888771741744569669006988345,41945152189828673927506035142104126,2733473160643470340087429076033,33330803136231573101355998246419046275895096356777480388333526115784368425581474649159,30830530399284353119650679734309961,3704068939758483449699226031179,24502874109260193320881697697502285,22392612138036380899976930207601749,1481023850745307100354381416260042962179158,30506011845625926320801133582652504,24015571422417713554258430401975387,26936099741556029352577140663915615,24503042583951422942627205405414496,265862475865002157194043504385235358820,380176407275923842260080016913644009504578146004178022,25962752089563983933327306921514088,180786690887057403723516010550748517485,30506011845625926320801136804271214,33087969524703356967530558421131549770761486444481729123024154530626091158649007674480,206045106109543777467506061348937241714,4199373112531194322840518399093,42837340469862738669863241236419708,43162591934802553608735312398390398,5268800961895575607762986800257,43486615319706200879726026239841414,33270094733349519067929257974896254668259212085642867203141511944039113435386995971211,33512928344877735201794190713249194531589512940524384643297988495256476471037647033484,138791064717,138791326862,138792375439,138790016144,138790802577,138791589010,138791982227,138792113300,138793161877,41944676733798531495709248820712598,41944914447302065171209562179835031,5120248157181329974775091893400,139867362457,139865527451,139865789596,42269433000960491897992718200411295,145238496416,145237447841,145236661411,145237841060,145238627493,145238758566,32845135913175140833626132769713166549234494647014445508020573013349642354280172524711,32845135913175140833665625682778609907431185589600211682867677979408728122998356612264,146312172714,146312631467,146312959148,33087969524703356967491065508066106412564795501895962948177049564567005389930823586989,140937696430,140938351791,42593713841115384949275560861865136,142011307185,142012093618,142013011123,142013207732,142014387381,142014452918,42918232394773811676058716882441399,5239090400952726481165407818936,42918707850803954107855503203833017,143087342778,143087146171,143085049020,143084786877,143085180094,143085573311,143086752960,143086949569,143087015106,143087408323,43242988661935772078342186262140100,144158790853,144158528710,144159577287,144160363721,5318318563466990818758951769290,43568240126875587017214257424110795,147384472780,147385390285,147386438862,147384997071,147386045648,147385914577,147387487442,148458673364,148457952469,148458738902,148459787479,33573636747759789235220930984771986139225397211658997828490002667001731461232125711577,149531956442,149531694299,149534315740,150605436126,150606222559,34059303970816221502950796461477865865885998921422032708802955769436457532533427836128,42269848960903835281478738002482401,42188739131948003989034980151104738,43162037289307330768059620097660131,8762595218031459531729805416699108,8762595218031459531729811590747365,42269611266746657269405941041075430,43567685481380364176538565123380455,120968510211652629891471774231115994344,111663914241150964783451531671501149417,42270799756893072633023721590887658,159525858200692207160373819950410896619,43811946032154885476094455557788908,44217594224227918884573400583509229,44542112777886345611356556604085486,44866631331544772338139712624661743,45191149885203199064922868645238000,43893095480028267547037878207059185,159525209876696388606557190382930498802,146230658288971620890431637675098117363,34401264526974030852492955592594676,25963197756440607443559670334100725,23366871025121762210432779341534454,3008972354015850380336616570000959266364566312797412747390030879031710582859797751,26349336804795580310876189608445428213180069720151057298005876332480546235042785301752,26936753373896771997326899487872249,231768110669998566455669977219511751716122872895895695170202839432564400518660911877494010,2931508511770125558515583161595,37159692081219339868212979138925820,32291636424574613711617968346076413,3169281252668908119266956416254,3169281252668872081673844430079,2614616411533125878225601434880,2614616411533125862831633339649,2614616409171798506208734876930,2852329912262680086762054227203,2852329916837526664636671988996,2733434475017242671953838478597,4437086614293784211702045218054,4437010451524426632295009490183,4437086614293820249297304687880,30830500683885788332523516058834185,3723878398533908730527935632650,3723878398533872701730916668683,3723878398533908756916214699276,3723869935610413541557664486669,3763492480381300689683561190670,2674044787859293618926168249615,2674044787859293621126533813520,4753961791930654664802058638609,4753999269073784576075503768850,3941811461496542637806823085331,3941850147122770305940413682964,3307908778618033211142551573781,3406927058127680724413459469590,3723878398533908756920509666583,2931567749578026538715247285528,2931509719957967308410813945113,3327718239459457803827758503194,5051104882929962842485103203611,4575694797429831507103957062940,4575714142308998702820923479325,3565402728330794740662689600799,3288099321908733349558586053920,3288099321908679299764377228577,4753999269073820613670763238690,4575714142308998702820921644323,4575714142308998702819847902500,4575714142308980677426222142757,4753999269073820613668615755046,4199315081582879438439014733095,4199373110022220940639400629544,4199373111202938668743985861929,4952064843050818288247933375786,4714380351523042100809141458220,4437086614293820240499064182061,4437086614293820249297305212206,4437086614293820249295157204271,3169281252668908119269104424240,3149471793893482829642153792817,2931567749577900431328611145010,2931567749578026538715785073971,2931567749578026538715784156468,2931567748397308810611199841589,4496476307207549781085215986998,4476666848432160529054062220599,34400878289681773813847194585011513,24015571433298488742719854550979898,26936159182022499016046890506032443,24015571433298488598595869039924540,36348603640773775629365205426771261,4437085405367964597072870511934,25962722379003041012127721604519231,25962722369331634563314672255538496,24015403004544226530929624579446081,24015492193046716318264766279849282,26936278003712760627722096963097923,30506011848043778176238358955201860,30506011840789484866328297576568134,244597423605431251003163463579737822535,8511596057678733677333649635334722478271710538272628732946270347085403189392585849086816794645832,157130338340917974085266258838436898182709917422921,5575692690974617825417313494770812951499969866,59459674890208201036099136939375703364598566099826459122177355,265862475865004575045682733644121642317,23933897005755848159244089678730574,34888101768912445249870628528559439,3114405128405215571334709015980356638424259097627136955729,3211666669366701461346791100682493295813825875,22392701337419202919728546404504916,354244615838900883189965544579389298006,38944454997077481061004461380474199,2896563935180329289225474785376220488996184,36997412994932236559161740448929113,265862394982955378107340423002442962266,220660610093619535775547870371511375196,30506011845625926320801142173078877,353584789282056866021444330250694628705,1039013190634648117970358758339947906804844231368565768666542424323345846095622413290239858019,303081509170366728758077727072353260901,2003742094175692808218062955834783149036902,34238985495089327314007140776121704,10544766670267242479508822560052658957732427532658234889578,30830976061325863755319075576911214,252563705030931376126233574522846287216,269067353400730753709159659210688050525996841099765305000286896834320802645697299326866802,7239232804119049745371730425634590856876680098575943128531986326590843,1211817838318201635222726793362570335505381500701886575705090367241278157035108946991069474752387727398271,4575714142308998702804813321600,34887794776707811614198458733532548,249905249019560549562810733912290760069,303081428020921273522829946884962129286,495763044556223140178174036725906135997960994839906727597877508510602396865928,36997413005813602061590891610772874,30830530399283615249872336041448844,37484250257423127868046414793086349,265863855375867962913309200399693518222,3288214172222996153545508918671,215853767104883583219713147952245758072589874319761750020608130928309453686211194700338577,2003742097826675095729135023214598039180690,38944762012251852933385782236812691,212690516020761455292052988652118087060,30506011840787713996916018015606165,1341079759840499971006083916684386130050996685400184214,2874788520043643710325391624171279861749143,30506011845625926573037897893189018,3746884554131760994724474461358798584930211228,25962752094399687247816819930994077,25962752094399687247816819124770206,297767842768886324380384625457659942303,25962752094407951443202838046872992,273045939292009046846402717195862617225845845116256396487247353749722006716381007158089121,38944762048520955687397962955101602,37159692087263968966286125012456868,279013818128926486552267304173624467307051318925824569096532921472439920680531407664485798,2880193821469335973430541766318724724397479,37484091789007808107531414598555048,3288235946907562943266064569769,25962752094399687139712835882325419,3288235946907562949865550255532,29858083936209869435160109865538991,265862394982955378107502585576793052592,26773880095735248403402004212553137,30830530399283615249887734573471154,1039013190634625883172255701868545075898206249926189265546100094790273903921525593852089898421,1039013190634648115252836965097478916047534648564791464194870953847809751961544854789818848694,8511596057678915943361762002285400419433334894031190766384201942446980049386033838176847093208504,36348613619248819020208302120736185,212686865177187307444816908431369082299,34401264526975211570229864594412988,272548616055599260204543915753417388333578459117659728058579405786535653460925411218593213,8141604095638547892120304075643675190909192072249525736899,3211666673355196804509224523548354820213675461,5620408538847735341439116704470729969573631431,61873882743110768079272927116355900239228074247995471080003017,297767761025218769217853953518480037322,36348613619248819020190709665764811,2439314167963311033738212672537607602214349,3288206923538307164594506208718,27867046876846710089434504546543342709160018064529104159659908679452785892160009835983,24015403015424558907461287151801808,4728248030571272513877362856824835262816523730,26286993318060046824709804441834963,204715715834672574343773432228915320276,265862475865002155865607695309296113109,196734749796073853808509927370574140888,4728117358819304884045101467504327380588139994,10544832519685995402349798394182754131959970044217669391835,5796875657426907450951078237463331395958005075094115221797456727774686,204715715923870747649659740058528388575,24015403003335005581428613681812960,174443973988401363246565036099699655027577094983116954663274223073,36997412994932088985341109347816931,3288099320875715681430851163620,43486476661956663344217073532376549,34238985495089327422093531833013734,275035232237648193414929866627252282112987849830139385673351874311360135130479456150787560,1341090720299871455868478214488672755377476238050760170,8511596057679037360169335582629508995321196498310471273323684153786583175349669382126674833217004,34401264526974473646414915732411885,25962752021863400093087530986477041,265862476172013705378482625205320029682,212690516020761455292179093841878455795,751327671079381300143742187551609514912241527158019572,36348613619248819002193903611188726,244597423605431250855607527588131935736,34401264547527393225536329593558521,303082807254484882779267842521732224507,3114405128404368115794575498863585692045426701708126655997,180786690887019922300633359198328100351]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1002351771068443863461244533792595060836471968622009257332638926374803782212980049563648593081296504699286964932420778215861779604782426877633143942426770788203678874759120001804484723485768057905201790186317095171553466828005022836543169116937897036430967843014288638164023603950800450625722985616433565078662382773510154075726562188776962440862130018944135062218617379475273455069026668119559896158673145475812092540862657492706126448171420756760879471255666769308051372455946326946116835529830716205163119568060701065001344863175793583714130329336578054123745201976479893871698331023441677627401300811886758816208243752323586421363290484670231837087956171040714190875783986660878065593299924325313613252935942609976674330314833469385699157283766115415816019125707775946675177569752705180164377166370763745666244144619695542606174663468851649716989953614667211019073865803413433928928547999671884437690704714670641326737470852102604562465023040493053217753465590395728089572100918103245554682149599698500022826666269020330149062468762272576000574796686645645573798874466283670211836652699771101037047078274859430859762711109971121261189558602867646225509602303234241012283646769259234082390598790754112829594415773963578378804331837358502927222266289302976759299389044458014468388474238923765912466144376967250057143773962048334469003141505406687447721529375047867816023778356456766658938272745726491298065136187758248004139435727810051765407023896756579063717517794359141232275224323325062753583103336328153126046449673392630905914415102330538492186082908209155999703207255652237353028738827830818655953266488141235787245546283208918362250229624951733052500371623377198017109025922917267782396848452578155485731560240067917605124760367071331861030632546288138020394677746915715648270921469211580605732819285016109559560326280036810342041248397282588691585474100455350625902664873498737067849228816484704366476144257468864529890423994838124847539741435734593157785339156281332560176932308398500656884985609673296850546070918761983674161762042254510711890291100794032016537915648113895780014713479482725201712773014389234898015117668214786728106896416386723658600203200664691362171467972701610580046018365191816063557071481504762245515267894937160262672985782905701461302823396501198477152823251025898051650455130928597337485501546170827494498503193057504487046507527541678394455681471089065324925085517703238267507049015248782862300591360978694144760859048180121838512484018608774822268809281242956260807419728858873010882547093773002867417431397570369020221747206377870538007011360364622373144946649669368651739770111085536813429089736974396169539841121950883856742636001970746420761866496556876859854986674200870517412954856726759180753650820940424167150422956754559950978634828133477950940339972800709024910386326470963318870877162826047579232717547882762791887567101294320497164977113865447371080835062931439204688600904622702868278283188004696288814333458580236095866520637729133219712142104400916615324497881146979402768203252390952629641459284793799454751943987672958840924948241410117064953963465786052653747357345969583919601646537555109227721772340010725137552058537903659535875316676351362315952129380870920387585641857855586056150020436465248252136750286619722936576694870035364189990056119647341809450965258659885256355215805209072955570163373512580631787381909262659043630988752258837568724774573010223031582491124589395280949809026589557601198151665974345848787559095443591876702466414106274330828471559293433360110730319076849250577880926306594830288899956956534973136679663657566364040661305948589353118465485769215045225385124883374675037732996447337894078824220170867078332985279634205667649579177228791457127123558225473096775207113716984462314582010818634354621960411094132567749355741408094798756283699783383710956387300181073359893154787585274268914502341765040500677672615956128069675054234179908372090495882585046447652021227785575606913892535698619405038760097753476951162394835816137651323669678178401128509087737079928746203355791057632106480785641733325424100630262575358071252037981307880375412043111018038863498487852980588537773070401557435648253882999035332696270722253912988628609770955780905658694853673010823105612461187970989670117887498665029787508783506507402933043457459512596666140194195223542274554859184627139502)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36348613619248819020208301852235267,36348613619248819020188510105638404,206045106109607850535945643300588557829,303082807254493345407579024947864147468,34887794776707664004217072038155790,2931567749430452586125570872850,244597423456872401069542031855323682325,244597423456872401069523947087263733271,38944762048520955777469957113124376,10074067314757822062222408266841544918311874074971525585807055585263281034821084786638453728181870454516389401,24015571422418008684149211246237210,2236792334680138111766393626917798454437722899755151021690219677241082525776269038994750608923,212690516020829156466243086382749718044,37484250253796350409202527539336733,45191318289781158529746954191279647,30506011840789484884347094132561442,3723878398533350242383841367588,25962752021863252519134941309998632,14808299225092788278620647887978696838375118378,4679299418722377842059979074421809297257437559737438410861762575738087906531922644258410964051367393276368427,134470283546630348015702813886870229444198434117167,1677031148742631301095789977472634523883057,244597423605431250855607595758121293363,2931567749430542671314674816564,32291636424574613711635562948040245,22068687851214777970012093631698488,1742442458415276322546730454003616658527805,30506011845625926320798943149823551,23366871025125746707152700604683841,1595459959802725429652189596414422045134519129371416131,33330803136231573101355998246419067230540286282582016908373295672533445967564273784392,353583896776798888393265819896591226445,1030085803425866628615685379664,32846217878076692014429947508117025374908150675951987587364375300170304983115085813332,138253991962742876746046859520825103958,33330803136231573101355998246419046275895096394891764345118395928461540551005100742232,4575734691981878789866722367066,34887794758573481057614517123651163,571203542257698300012282642568779262471113832156815393486684231576334304804920008460313893968997216851548,377178135908714151525500190122170624356100795231704670,4282233123276535247531950838859133605558687327,2814898825899734948486219871193763530479200,289791500574969112473386983034631886434,36348603640774365979214356245157476,180786690877151461277913056608269047398,29858083927747388806012275816666728,285803329829580036330057194135986017899,121319087369427989526499044688662689905019254314607,271179793743946081863423007803809994360,364893775406649245656377290278042670714,36348613544293647100473241506715259,993845963730354090201080174089524756296421469681981052,265862394982954168886535065768265520765,30506011845625926573000522282571393,24015403000916416018380011912566402,26936109645076343599583945768343174,22068687852419423748623281525495434,24016086405474498940258565040117394,1101598100833398757870815965617958307343295824754349715,24015403015424706445376282910922388,3704068939758213198527815980700,41965017434389698994899431035885241410077246356048445281603365106438444703,30830530399283615249872344632399520,3723869935610413561348873787042,212690515951494842859704873955001112227,353584464694173729691511836379152717477,3763488853013491957046961411750,353584464743682867896637870471059150503,30506011845625926320798934558873256,29858083936209869507277086659188394,244597423605431251003613893911219836587,206045106139284562441307294615890335409,4152127990820226573958276153550868164364326363594021326639509989856947,252563705030939839788697532302248220340,25962752089563983933305310782461621,25962682755250377395114879172908726,24224542703923468081421020558183801401008814298720576382465655445133254588682059814583,289786957275600183955413381805773592251,949721497678293492945360130498870487463073426594382349790163621096279478486235640024585939668068229093055,24989711416483701102559725712348865,487093656700585582887724140701718902263125542491391062947515176644,180789044280397931634582743388680099528,24014897915335315691232747059418827,249905248999747460172139049569671026380,200727545099191854217987136265122158286,25962752079892577412450068075026127,3723869935315211557992236619474,303082807254493345260005092149665470163,348267877318712142683245419468543039189,244597423605440923148112631487037478614,244597423456874818921181256715626518231,351586159847331051444157930458828609241,244597423605431251003613893911756838619,1039013190634648117970358758339947906804844231368565768666542424323345846095622413290239858396,8000695291518469504031107297368717556628176654895965876008613339717397113332208967897930078333543337776551646,24015403004542750683273349849847529,47597880613737647131203147368201426401246728315639658069955389953559402221,47597880613737647131203147368201426408557887940648768404334807730127017714,25962752021862366931282220647487222,281815159173344404860799690075618580215,36997412994932088985209150772516600,196739779833645886687998519554443843322,36348613544294680064089377620137724,24015571433298341168771663995901694,30506011840789485334709255087101695,163706025371166080703984609698564168187927975171842,3723874771756449886640411514628,281815159004974888111431000675795244806,244597424051107799771622916636940867335,22068687851210498055109441380161289,3723877190198438969444136556298,303082807254490927555939795688977864459,30506011840789485172573072236779276,38944762012252443247195142530569998,36348613544294975410161736666748690,4437086614293820249295156975380,1039013190634611044596392777750820615023402165316482999627230266978198631517649639781105571605,30505942510102213083120784878835480,196739780002075849433127916062397175581,271179956122074826697839982942993782560,24015571418791378817263514471896865,34400957517844730800042557158233890,18912295173486079677984819229633583963801294631,1039013190634611044596945079231408100625792083408604819244837290045146070971642676042419050281,34401264523347696187571032771794731,1211771632513104737703072128809954988631234830723841666808637872545620947814820104445670247123116994500397,303082807343626238195071916825347626799,3169277634155644630609611986736,3169272790188170816862733473586,27748455833809861944499745350948660,38944762048520955543267370710374197,38944762012252738377101307678594870,34400759437766595860423767918942009,34400759437766595860423767918647098,4199373110760162767775937894204,2896650335486922270927977336381814061733693,271180036964461581656322212317681588030,271180767418438420582623331999615293247,29858083932583091976322824780814144,38944752108732128964166139625084740,265862394982954168886372903193915430731,265862394705648344612942549387177367375,265862475835275876673440246468148991825,354244615838900884223001227105633670995,4753998060147964961446329063253,281815158925743098229357965640493078363,5620277838513471104152997434859958932336875356,3383679019506195164679838232448158383390542095068301686511282872751968,4753999269073820598275452966754,30506011848043777960030401059362659,37484418617267437644061476641085286,30505982130228837633523022038734695,204715716399240931513455381269547980649,30505942510100884917547477791119210,269067353400730753709348378837358104983604865015519419269257863845953965301482970148149099,2814891514334511264904423498508034680887148,2253109510309658354225924272152640004234452246669622970898594472921682245268648233752987178869,122688149377,22068687892318255800852101250422664,33087969524703356967530559827423044799141475962495636167033731009209488774045556447114,271177440578339363776039418811367200652,54455112777958980425613,28292005697021309381795651516053680629409530382799767476831401297920459036691640260495,1426203646406363384273394833296,37159692092102476167878035281909649,21905774902143333542426947486848914,21905774902143333542429148926023571,32291636405231357677767748917237652,23853123972658047252902510973786005,23853123972656866553195402505590678,36835133924361464179372770690439063,36672854840491327065958419338991512,2931588309728765365812755437466,3288105366537777359709937375131,3169277632975053047279622985628,29858083936209869489209903001540515,29858083932583092084409215837706148,4437010451524300507314308257701,3169277634155644652601455581094,4437086614293658086721343985575,24016086405474351366305971874011048,2931508511770089520916028692393,29858083932583092084461992395839402,29858083918075539419082903215708075,23853846944154740722340325673244588,29858083936209869489207703440496557,3723874771756197649870732564399,32453915507237153225034192329906096,5397655544949697129464526444465,5348137943378281918468561475506,5149915193842761513585971795891,5159874335076400882013458012085,5358043881839388128300522248118,5437269626206829298261298419639,5476883707463961467058070394808,5159816296010221388152397010873,24015403015424558907461287150884797,22068687852418981315028874801878974,36348613619248818894087720539559871,34401264547528721337057643718285248,36348613544294975211994556972963777,2931588308253061875310080956354,25962752094399687139728229582411715,244597423536106608803632598522237720518,3723869935315211555790528485319,4575714142308980675212971579336,265862475855098636879760462186579236809,265863855375866753692341680591165986762,19472262163277692097322184831277003,19473292221276414624823875779172300,17850422154415481065726518270891981,8511596057679037375000674771192714300132474347907003294733121988147982215340080253651515486934991,2439425823114748954056358815575385381967824,1039013190634648117065511787391396829556197414646235746198418323145810510618828197784886613969,8511596057678915958194910442242935498788991397856399226415482005617769757717829967292084692359123,30505982130228099313362727255840724,204715715923878000761675388690687989717,275037782020221967068594259979454083251593130033003899866059796754869817566128883176478678,41657524977319446616675792362226858838780171884504,69726994912659791738703455342272610374218552589483628415619516682891903145590778085466702180752201689,8511596057678733766273735628953798565213738263770007468236902391069049316704467302412296031475674,163706025371154781616953599482190788302644208736219,147926982216577348049649266767891886658371564306090898775029301339583366100765659870116216022450477020,993848156205877428237179536917616913653569662451259357,163707363317855402327695093332853109212567240611806,150108592584291872468839928674178061955965793093234136140792955247477026928015995083617067516372096991,153389468671466389930313873713680922920856828762365661426600540341688744575822421193609936897560811490,1287202963437332084736957993318950218541094544068843491,1238694229813411884078384229878293257173961785381978531215817240723722623350375309253126960290118654924772,883695410659063689620572561722972273280041325742381515154728785893,447606166683197760683615782468577704922341420401486074406953392102,5796875657426907450951078237463331395957985266844560836098429167081447,46935312964445753007609410805422831957811421854311300960659787628074670056,43829788191502278694889,55635704398676391729130,330041766593454182076880875,37159692092101738298115086899845100,26773830569670458164952863059580909,8762595218031459423623622881810414,8762981469831269181649889574098927,43162017529416284924488251405866992,41945072953197184699051416328706033,42918628614172464879400884390434802,43567665721489318332967196431587315,29858083927747388805944096699488244,43161958108293513674419926818985973,43567606300366547082898871844706294,219331625674938512720687923119402358775,15482503036180524277273648084636045031568211438306765986670059850289906933057610749944,3169281252668782003083959244793,4199335635830786269336103491578,36348603713315375554471914755364859,1039013190634625883171703400387957590418401007865070654274197976664489178226947759290545772540,4728297049178066305686955455784187424462182397,1229735796255624068907186376101137332438842603468867789653580912871661843854857747188565661261392436959230,134472424723106939207234248642292015580937899513855]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 40705299045995467929255147916898629664380160957193490704250830221411862873280994853370878312895318330277440243797565117864345201200840665674764234814605139777512123841325906363537722390018321569267711556631584113010355095924618230417817526343261516818176205998141811473449858323871502597263178439555902458162338431489905526227331284535900150142892213908032654842876478552205620480354703422507725459487018887524094166886864275663658767139395732298417417390764816670389625089122816269859982108026712677176150519798441272840739049483897088405142049429556407439050851066578973093369840329447002720769795879019831016958136770462063253626809005490271311093280438641271068279802437238652709554350973790055871872515593228107403116756792290651453498284914934302161452812154558863793590571781703841045458156920989575343315714277916487275859995267394991337831778929410103706386781462662010783484402474762208970622597442905517001532452502299590625295676314504646245990606339761218503237167406664777313375396393577585662418918108707774891574896936874264511720880295189617189846767854375493820765425319210927905903112589675050861009185835733766269776013727127216574070092702369400515384390980555590378863123024675879856083760354960471711288206039238012925073915966938145529852899814043392197835829140290348465913078771957103778767077973180761026043069133380475402074425507821923732069329323512811085937857218222551454906788719400995187090147845883340419455749923641161833548760510035610355660607438246113624390569957343710726518451823597515250946552589794015250697445235202514110969470889866206793721080898395834303017254787661171297983347949967330436896837358233493896736473683916104500152831560115955206972245323728521527202703848217909436233159058232599905235595326905894610246140291134276645674440614950696387777831367726080091420454170012921045119574045503128675783866734081424622339772523763142451022561467721483489864081988996113160581054842842969525709720727983283162090915750973156656961648185933494772124643430061133573630893944527291464449544966467469045784474568741749952350825370164716663453549572441604484301401549244313500332382685497739412470101846118264335947471568028382365221162512432448415949340771149527906628881271920840381695720474316426948354247477843437882161775447714672540566333577156889932840762832460930377792516491060110680966298304499844400272424981156920804243153847679169012474473779596219245897502061946434346837332804084862107442920716122702320928683067826243065066983720190831565595094509261485186587322668447606651336267189796349912465290288866577118989537387527287794249592396582182832368188485015138866492616607157998580180803427972435431570893579727315126345010778392218552551803778358788092260044669287357590723578099205442896442517676357242266080348826076962951994482081378551949451911681830429320222026811999856863823020369318532758774673329889071447231097514692226797237484593524228487671825500434693911304979314648107566076675652450994946404452325602372150842584879410768803992780329577563286512842457663705516266025864164992387766285890891606322769723646492405200207265791533011438936405777630629553152439598102432089594398364772592160084798569398416012143076795390565801050648098685805021185288665918019782227389489537737458171253693301068556066940469198611506973418227455651466768069448984140360204221813968627034580077119513685121397391912134992507568014904327534298092927120293052130195120261650712471346933791789765693384731325581833659402819415322929621187599843070102903910733950081510628954900789764266138470683013675353728184816748054020833676097121179843978488289431662539905743596793340523872732556771639120451968339543734057214430419775457850423388485091861696731173601442847090477944981358673398926656938125727253992351000572038279185265119108745182419088379522335154988867672388973019954090128325727584327342895551187354858226188598654878060383454214566667384293511077806168060539033228759306567503087906242932797590038525761357494604456089305582502974317869354467659616869361458257935127023814928441752624605279709331016448624473447157162722815390972510729525134438)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [151203619704477460380248447912622422549483560648214769769739884425681568108196238244491539193672407040,41965017434389698994899431035885241410077246356043609283158967218520299522,37484250253795317373506799905511428,44542112798441774127815972010235911,30506011840789337598651277476894739,2901971893439123215611988925883110001842196,25962752021863399894898354881599509,99063207958,180786690887057399443330880924664698903,38944762048520955777485337659217945,25962682755250377395092883033856028,9927175895586832950873727163274843451775660381575003669790720982407609919003803410728664849870157733140633631,2896563935017990779398043879188531699062816,13045727517036719166927110706241671148081301497456006076449,37159692092101738279995128829876258,4714380351523042100796253968419,36672854840491326939714692990801956,1039013190634633295678089653582586792123721838443000122071627376892569808362603718830609307685,37159692092102476149758077211940902,2177945402042579981707936028535229224818728,319035490701483668695998192959147776042,102286268459,303082807343622610384487175481714808876,36348613582981044305644446177335341,24989711416489013764852949767591983,1481004571746467187767210688394810408146997,25962752089563983915312908680468536,36997413005813602061590875504646201,3288119873500074831258585700411,26936278024267008336379222115620925,36997412991305459100454209546623039,30830500683885788332508126117271618,24015403004543193477223899436587078,364890367446768142612498218911770253385,66696020751470984332238641286424865389959195665997090630244429,116933333969616434252208668891460359412122296522830,23728934877907250036687133182407866278515841104,528259996122553125859839694090074859684572028957901408817184348252,1287202231928277182200142455520274339261030427176409192,36997412993723310739679069849524330,30505942508893287263437985714706540,244597423605431250855589576961565300845,4437085405367838472092169279599,244597423605431251003613896115611932784,244597423536106608803200252953178314866,4753998060147892886247217993843,175397146434560846171046504265105433202310553966708,38944762048520955777467745472911477,297767842768886323494886853526443300982,38944752108731538506212998047078519,244597423536106608803182234156890822776,1595404420867097256681728889255074673556724579534215292,271180036964486970131641859677476362367,32454083870705731396463146419361922,99061635204,34238985495091836323404952289515653,43243523518530599723453031593023622,265863855375867962913309200400767260807,489430664676057410740947498483243516037235292553504509251969671885169647589519,147921341859508860423072876287777789224368496618659850722775197590252343051522408556538296402550626449,120541452441,446097317110909466358945948,29938936276056856999527197572896927,25151990495518135063633940775213216,30505982130228099601593102870288548,2786699492810601519726889402467406474279619496277705826563244718960071559149099182,2357306247030429951114795391154,2357312293725581489278889859253,244597423575730362205191447295957571767,40288013329350044784824,239227959216143555953155846041361608450019167376420150996542301425287960457505841859696835,18724300374934862103932315077400724228817387777446812299010369334740885098961015025289808173242571,1229689590450519019264736806871939651225955575677712758311101662305395684479264562852664529072698630248654,18824324472458768444223765541558481,153389468671466390355413525114066732867662499534353788705228538591092484635677062690696323978797422805,3763604910482614933174003079382,303082807224773112025065313769204488407,2991094064390740015298436864218,3733735970368301969457898133724,170161873746807304459255694329128425693,33330803136231573101367519188948073391826885390163364770147872741128967155790797773023,38944762012251705233330202360158432,3149775534528426873972482454900311751813044531010278973432979193338031028617779426,34400957528726243840259128787343591,38944762048520955687397951949019369,38944454997077333360948881503820010,290171714524713996807051499,223313615651030383404183614100663341566804570550905024038447454164706856553104773842639084,10544832519685995402361097481243455565282529632310850427117,2297891166231496493352251136242,13045703612716251209450631412160254811262393734223989610739,30505982130228099295277959464392948,34401264547526212615892416237639926,42269215117471162128203851665414391,303081509101040876746742897576557943033,159524074002298770107112958941562673403,159524073982491729478546874542639814909,30505982130228099601588705628559614,250574081738822964200127396881602025732,341258444614200906684619427034428554374291904668997893,3723878398533656491556548155654,36348603679460730148707435671460103,180786690887019920234345788377034660106,9926833213547287253518063222011398089803861265489670336026398797590008783964128687128590442065989190465001742,1677031148742581747226443937787369229162767,150114232941360359974021768995009508023724934604239643585239514691254699486013521855350560470567655697,1341088528805853139772584984166979449330350821752609044,196739780002075849433127916062397470997,2482855021561657932582475191281853432862998,107677697782156332955455546982673157297491663838976164132886808,3114405128404368115794575498863620751041787512733856766233,5620457525548188950950143414262557164762896666,37484121499568750956658012177537307,69726994904505679529532696391419278626555627489162606372118072736273345899145869141805792006124247326,47371563053654512605473,24097879703071222736186783418554660,3773350051625434138254670108966,159524073923070607592848621346408044840,23366871025121762678820335533168939,26044713632156326664020482336889139,29938936276057447385418354583804213,2941454345225658593522458630455,117293223019939310667490138593108784160215018871096,29937381323014864230424498669721914,244597423575730362205191449495249262912,108163253709872121097180705671958349816611776010570,3016268536164266604342102009509224348615480805237666945356,34401264547526950485664162055493970,8511596057679219500209320933293112999686239052804501020374283126228099572753493275928253475232083,114098477398,30505942510100884899528681235126615,1607519186605733576692537134727423810386756514615499097,30505942510100884899528680966625629,14318385238670156880119376792930452329707641186,18418567331989838239479334831397221,348932491296809660466281005539713423719,1731607412549185568706186975908081077684713429622251969881387280282692422723332419898811259242,140914881526516225318308131789267147116,1306821215038127908863535456015837072759150,4437085405367838472087873821039,159524074101333973249943380936176966001,14767376979867085314798589668497779,30505982130228099601593103407552885,33103031852386599208192030580414839,18255951471602712281840619870493055,159522938108131595944462768744120621441,10036277347945685492974324392259885426995894666,30912769329898183998633059850656140,37021716816154476719486443126214184490145193128090292712405739357953052136527670004294116924444974699670851868917378101025170,2444833121384399901101613809343168762124692,36348613544294532688310568200706453,25962722379003040868005932969007512,159517501897453097896885473851262933401,122688936346,2036333434998774209896703548330847412984219,388068877769407265973049757,3723874771756359772853804767646,29694695652019903522999088979581343,388071239078751689385286049,25962682755250377268992095346792867,666208714904648344712095542500692697496773527479963495150712671877876515970440638523849150349337121562132808583256486,281815158925743098524559968990955739560,19473212983437327904354151263148457,40640717869466608848453912939541407559115756295061340793364133174310967724,159524561017813745289996146464278452653,2052652361666616801837239256099342342265264,1306821211143905274634559953927081902479795,290168320450019574902430132,49585583561613329501984357056537209731552647699624729397842196930013600184,36348613619248819002176310619412922,303082807254493345260005144928639523259,1039013190634611044596392777750820615023402165316483043189354758839354076257666522818698189244,38944752108731390950274806880147901,13167719555614527817531649824205329782929833043260092815806,2341312180296284739086411122333524329667007,330042799611146500409760192,180786690877116401986188172019386980802,34401264547526950503678560564976067,35421207493800379324869,127620492594212726163245535252710431177,2703769857682865580741826779595,15578613939272752863787444742396364,25962722379003040958084526076074445,19473014841702500154664995919534543,14986323062073269459739214416714307658248223391453329224824644238350084488246124840990145831672273,232140618005263095088978386,9927283403334457485479315729519979272967329206143429964766181821234690133695618770626396684653303089686026708,25111423198109535113332885581654124277511383157483258131880411,134831243016389200937350732060949994734094838241758,1496748683559338275923789573420080080966150396565920225,212686865157389938222717651478962510306,183440278832886201201612417223698749923,460617562613519507898079720,2308629782406485103059315327275121925298666,3268295909090913988742438033899,435153122846065444136442865348146075702621203188826907880246197838431709993452,370020072650075084210684186280759127535156836814404090608051306833980574570989,49585583561613329501984357056671030550256041321668513355264829525975276014,8438462922218652144573797151906287,138253748573827632040485981406441773552,446118420186129790085994993,18824324472457735318339504377698802,3763488853013203693685460867571,250574081778457597195904783995239504372,3169277632975053034082530236917,16876707997217668506081742960466422,3169281252668854067275066939895,1486468365370321746775119793369729260952056,2009142084206316353665429595411869469874681,14318020388176185384215104365935133688061860346,16876708003264511231464729559439867,24502874143112625009266541457873404,36348613582981044467807019185248765,30830530399284352705286530546440702,2069001871613459173593639282677774916884991]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 384658495328076616164878142194137529630126222309247852983820787073478344621400596731380357535433336609720459244956233277991683624674614008136338057692668052673401225821205575009064896694408329399832025659017553375210709534887385573053231583055393691343386292312608369253097415244625346697587758727283927847473475886233285178792868394945372717582438876507883866606565724261999379641322643969678473795248578077173219174864842881845474079435039099706412673308272738146933157765627806286993212114674514312099921568313385172005319144617132620417376021359656713939028252386453686986116945049790372024402515833242843370250469594385950687247483376221207812278450461010378430651860747255372204396402091747698714119137632682628231726706224890318510168847938688376477779288602004372660970129413022505862070956805283585851600565205506075299847901645811355787860044980261070566145418009407710119992804040075159179663542662988319495750278414977462996392091203642002863966303360075307489459487715842533507463234618564737273854712311743730079563940968419883745207323033556649635203954373395525506517859451358202233583763774931329139672300436048239779450848077459975447120715588078895730656719671837296948899916749731110291058578765134855333322468131533819548313283721549963767526807736248552555691388839213559491966717841497237457503236109784048316641565769557145703088707811132211047466983474883307701966831432112762463559549229929461284491085954173510326849673373516288237786112631710674385837356021118489008666505981419895669702127958000064303240397632992872131239391395233445085161555971093379718226399051190869865558339428493431679748825875168270763151980350934389977761600050461869657605911175281567007260471562387574273847749892423735479594866946209308321407957430375235975734131273231786677106319433719886458059494957995342419343109972592158588305498032315549213414946787627107230427353097803457929756093671639231227559386532980833755079889175017407006757305711557262126613897920358312527867511091159540538122912938598725094059432919322341992112255494191925984348305755790510343804223666928178863210069569756676729202764741341819489055242686377365219429754809820353067847216126321637970998964710813357330153427537500010166193491165546381468514933665080197610246311251360480217475403938596085919543962760143529675236810102898220920082573031625495067721449897863283333385298140647474969216256134583007453201090813092329379588322612864085793374603399449503528289029595487060371293009690000288096752832305577513611751528415701050566254301247420016430549153869527610123707817543696350294380731553343850324409317441409192371782300980052008456076302414684709749391654072561681444730076822595100025210916925594252810321008263519903135471043323436080657818246188992618856074249276380885456761405103154513718060430635150632437979097101852477556736307896016761236362514750191764091409786501358777750201734352380945052881897723113175694796653201463078226861145875882693619429716569204566658639662144349533155983376359424747350473692367229933195020282737397598023557476821275645638081977386650916039637560419539395239581860387329062302800388395890750095905504319839666159142421277681079916281773169395262499233746830254871292139353187164879227009898676929631853134726759788962221500921258408321354112755666376038143215100293758842708727615762211350479729453938368953228992788127655937114319723985771062804007989065721260960971400413862230733526416047201816339922454682907932943989720979415579002427126674547650411524889717769265631390155133894226857902064997661906490447131316642609662678010107819332170092085128196116259116404465748077252880164992044204342511870672428947922849447841348809860743958131800095238117775002075526716585012765957285176312068544196644173458402099529873081385955048144645047230227268994229877884999941480165176263247410357950301633798034)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3723869935167637605399876246016,3723874771756359777255073028609,4753999269073694484289868012034,4753961791635416667837070055939,4575698425240308019120022460932,34401264547526065005911029542263301,1039013190634625883173028764859252286918983462012034104172389049141108485794990220569709287942,1747849760579853134780197362418268106660359,25962722379003040994113323095038472,150108592584291872468884416360136583892868759402901437806049108265262092561878423264284848671115614729,38944752108731095784355229017348618,2896598495838287357994034758253653700909579,1225131512200401033347616665294446916803084,150108592584291872468854771773390300819632745388013970050589882681477555136877998805861054213262842382,18724300374934862052040267787314565786237405854780964529614322442545098427574383309292413051738639,13203522181380874157370691610346478247218813456,1229689590450519019264858290381184276073181775420123546592434656934921017342100090253173733251723050785297,8511596057678915958194909227468153912605453360783255198659163754764810810183882435420671341664787,1101598100833398757870815965617958307325277028198357524,3016268536164266604342101360234427708220789828257075796501,949721497678293492945360145348302410758094263477074128393715140595864092386098626651093615933093272001046,413046755310814839438456815484394333870361783832884797891529513495,53119277691170098161150952058023046763207615493375967314085409332598839836,45168465899667368678026113304679913441983937957435682002538181426782050845,2060145019191591904061881326110,2060145019929749903983484869151,2009142086154061569830041111404025210837536,18323802805699691463483248507399556936739093273788444095849695595226953140975229663280435295590945,28337477783843713489442,528259996122553125861043972448402215669221564191593622248404130339,13144250228509732085025277803941118475626628276869793126948,81324306018633831141613225403038072559144399669550427779848183926776231902791827017415152419266954170884779579941,41525058341184281106693884767106244652430010817888936249022916517259483686,2896565264570584359434665211514711220230695,14604483842678171126063670352779818,13044985212682235194463332020877268883933858756115729291821,9456006026617632002532508992797327201161812530,204715715834671364975213941032007899699,350926333013140101358080030046031256116,38944762048520955651366955906538038,146232362051026259253712643621189065273,20690355645787014686121191260035643,1388506263144673708537363877336868237777471,30506011840787713996916020431526465,4575734694490635975088954448454,2874788522477691342063081152862347763980872,26936109643867417779956117622102602,8762912169371864912962428359252556,343793103576740348993688494503567491138707615020702235141242021409169824914006,388070943804739122054142551,949721497678293492945178005294747232911741162414777776570240071003295928022183623983338174438488239675992,1263277701442455108068966326880870704355929,36997412993723310739547111274224224,3763488853012987520906568309346,1436853423591922451833212962943371076692218440777636451,37484418632985982074279877377727076,281815159470502001936583259827099408997,30830500683885788242392149883525734,159517501897453101881904655315403971176,303082726124854930800897401726894873194,3288214185357366171002347068035,2297891165050778758643886168710,30830500683886525986080696978283143,69726994904507668822478349108367303487292649392674100434115568865737598734643509284921848971553151639,996767506261729140419416827554299739851031915157592732,4179560028158991884237173529245,993845963730354090201972629828691740098415605212879518,106868981665904037978727207500559821210940882031427075038714527,43243335325048703648575686997056160,37159741609703309695206124794845857,30505942510100884899464909291297442,227315350190570389196951915093632981668,36541956938209240966662420811063165305217582471845,1069699889406013868998261840555,19473014846539531868895199793552045,83086567264701361609020360454845110963,298442191917257149980418887235772586676,406205100536736395281015997740397328952254613890898124560462040474127355517621,36429733317878731373643538887613111,169494825681491787930001050630033709753,252570520663333108910138647590993304250,1287202962679106736687261877935975113250463131167529659,36672904358092898354925688955771580,26936278010966315509361283783072446,1583419743359142987388688670030970116413065863226301127,18823977806930198898093036393470665,1306817891319626282659812391102177872714443,211377857977195503992454463188029231904694225448325107820279189521866654731118728223038156,134831242798593198850035110392935510854925107665620,84215161072556630390950479571721300708722652312532352550836240144728883314238233021169934061973641941,1592446343738852129324425088957123710064203572242324182,26286993318060046824709805784013527,122767958524504222989158128083944679940879958142622329047204843934773954357695569859279324676417657563,22392612131991309025996220290669276,19473411045387626820619936936368862,46773449741213293651302512172893380524831011871456,33103002166009043196203233568365283,250567915232603412913353430185436879591,1039013190634648117065511787391396829556197414646235773423666132812457419434604406446904220392,4277165383049748670725975678748801449475462055471333984968763489136429527569373924648674504889149356644908035077081307881,36429148956981105958248067685849835,1225138824577119218635777078261000132369133,36347989618888102827630134586546927,137394892148245466316869732586806952464659808131825,25111423254985698341095803805211146194404319159180538088332019,3169277634155644667994081368822,30830500677841159234443774994193144,1287202963437326636231403270948787185835954454936427257,26309973458911816350915357375796114938979361594107,4040897443360881755720910543613,290172598959535249886321406,14571684265153618763135999808107090997171665969623229039505073539750578821501162724117,41657524960963959850114272443703956408225908235049,204710522983212065327464236343005190954,285804709201811064316636008327815830315,3831672420585703273945420019742591548696688969573855614466540440085778290398534448,1725642299476945756775521221357252782908120628587084174863259559631668,3288099321908715335158465960758,3288235946022119232128468523832,29694695637511465467954251117861690,23853213104339695100575195242535739,25962722369331634527283676212894524,159525615465484265306127870289432189767,3288214185357366197390626134856,546329209269126762632302446688593689638892361587204096438724303692,7185372117009398029274453119819309335642628121213823821926423788100430,6147526108626500119588033140496078706374490572538022899691370819623760,38734209426876690739063992791138856745017173711697,1229729234503449719870988121894108841403319060451006988160387851839272168177862099404434837390448027769686,121319087369427323371008308165183199401885728611160,1039013190634677759840356863891343275867546208038562536104364869538009948174261531961130916699,30830500683885788242436133570354012,354246563187936337726579457820912327517,26505051724010962373589757402108613075630142990307273709628807618226133862,2177945404801116462586411520497713007827817,159525210124318249928573527304909101930,10544766676478624438165159962418319498990401784627679730541,159522937622851845070133635881290472304,1306758734506762879064772511450476960717682,204715715923878002532706965746575612796,159525615465468548089376847456107928445,30830530399282434243902862874024831,159517501808279100893710101171111762820,14987908427791193491983169240438849715256564641,591097437698619495079716908226541630865912437536555653997507398035313424063622278086686487164317796748421990082681771,28162508963178521280503316532192751028666057827825961445737333563806096377,1352739103310637723650448339113363332583760426876764506059695972392386532369170080192518003711]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1416050151289542030831773334447621837541025805783305367399171016134578836110093241539785363258935486669539378169169289511161364588109730923337657949279487684935633005298339870608840474986931412346574262671163765592413096297690775723554478540032351965415191827807104344361776623700630111038544627364363184988240830569805659065923867926598904797698431955287387993371562008464274912971577116182874573821945925860823995844073917312071942093962699663738665612896376807464013441942932164425899263056233292695590603404673639786589025955065032093347151259198985792053539450943690256341966798001142361290090075665958026656981128759656830967768914622654204968025261620117881147474125574027566967068001406804465550291856025853323974002766782574362475992826918268702448789021398373071431190368436447182705468479421293982724404657425446337274124316658605090394705731006303794961399133607879937628805204082508329779524682861222798118277597170963704707045950320386512012767576372712349051279348226034568892230618427994563020573801711800256476332895047489020498690421210597442916992669593190946846856656614793553195923834992879340824139795312396785715556988012373463244377399350779549031274592786948191540070327522850613435443292011273501460568243516071372996109740755822511932625797325513007648099737379489991040522481639261037134378849889333744210726386402732923210106205956377509330609792769900638108001068796470535929746465071950365310004209142762891677694754617221867322646584271490528619381359905993072245523105231924630324155931135100550048794634677402388324572356205693790259868264709124298044500017043398681112147161392990952385259139035298349019051347608120847639621854774617474991961251227217124260140040091055813050360497625256276387171980536514773451216562692627487373670558632287346873444446605473007381754437026900051508991884411596250377586633432079518211570136673102774321977547543988880553786727477436715262361442325499732196150145201003207680474146594922572628466768871862162082085503808226864304778842646813012106105719629045345420179765313844815141454734670566711038161843310921059082383949196543649245443183920047450965706572267980855076204573303642169476155484541679193413098225888509677680918338962448436711956241939228124261477217316062925136413179611520042052497069909190622311054513924698426757797196949217812871277343802422354422219973605673661991641093502928663847059384683767041543215351245568123495858537624931694941173344250718036336761661679838077634831280248509159241276714521520655653837599484547747302437638293768546071480933254996787597307171776868840610213544132033167684617761106253154317121038634924481450425385123610170578135151710306309353620135326543431726108012442591958063739605167296367787270856378139320156734075760491143710148314058725160372111837010271597482890726565126527179505162977501200336268697130984404207093973495502319432957300947184565450028528516203946563936216244930622125342383421296839523140716392958368187312554009991913534507290090322914647743856254836094469296169149122192919412642251252528071052018729081520502310422249139383722522521745126925888448848581100459218514587796131954131911733928152084438934249927499655718448632243008401147394602652874574920871221642481089468444217043891948894620110309683206594229457064115489893384281528554543171165959970663021699705704135327575896463363984811799708243556874167477717293380052146668852944405727392914467335322493362)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [36348613582981044305651044321107036,24015571418791378817272311907097736,82526759442496078333705598162202620753628321077424058119981762211407591492815488827810686213972654693248593730788,4575714142751846661379248823530,285804709439495551859429021114890132744,22068687851214777970012095779478804,303082239337118504847311062328131460374,15482503036180302990003428726438911589942534489606026527265534376264187810629625683252,33270094733349519067937489715993333536813687539334554834538531781116418940213061393717,4679299418175064327023583441700396717218773310068813485412135067576902414646792112364232595283968429731716421,69726994904504187013218096016696687313368387714455004087730008737345333922819233592505008597897747782,34401264523347696187571032771697992,137395427066677095457646972267588914289944867282251,447606166437974528901801482594923707482724822594568421091072646479,26936753373896624423361109497650513,26936753373896624423361113792879955,760314709092209805886064218746441315951114127377983809053931216214,24015571433296865213048790492388696,30506001937267399713873821238074713,37484250257424161011815332364721498,196734181541973276900448600354816367964,265863855068857623359001335084450585950,265863855385767855564563582384811285855,38944762048520955651369154661358945,1287211732447286754534100815122849225521768033678695779,244597423456872401069524013058767691108,43812114436732844940918541103832421,175401428183101427229613827673078337083423846735208,37159692092102181001852897859116393,212690516020817067208064954489512500588,206045106109607851421407377639230086510,561542323029446897688746464337260645429903782901160529258563866836914458826009909874281783851780909716985402606656880,7780118508980580286058754313999571518935426335665024588832306899266325076497791965066114217160564219972066673,13045727517036719101590237639160722680409099958580824579442,11770990589345520778158051133832090484099959744360519998835,34059303970816221502950796461477865865885998959536316665587825582113629657957053930869,44542281176419676068179488824008054,353584464723875827563219691251489119607,244597423456874818921181256714821082488,561516921119455020817289760570470814886452464808474553098875066495685560258396684671024623243914168619293281711725949,308711158292219181943811869653385377004383569770532589572641665177871569297368510788713153893345235240598352147678533661932133766,265862394982954168886102676221156924807,6228501407577807206398004583455540034948859220583401239696145290567051,121319354978374359577964099074269142554329829449101,1287211731688800043706501192386340297156997186542017935,58862568374311256329405420677104155423026272332320249501718621103188974993,875470296023690603337077613609163003635685504832145675377007271326,271180767448148981525418415401665830304,5486522377953713192277177360387315661870833057,297767842768886324823052404841415876002,36348613544294089822331009730649508,16994431118981290431883907849851862495764422060,38944752108732128910125143119895981,188998312146058968138545730008404739886275250491799331189451997892262737327155117908139446,33207904660844987030968,16414655299962621923903409138149459077779430845,3773387536591478903402006683071,112906711155229565046484294556570112137234322365892,30505982130228099583510535177149894,3307912409379988781548408610247,175391571084922353105999312336005791158009292398026,93181434962684497142416969993254473916678433938898,230705175093261199092659863587193127946942442047749784827498710516763655183845,2950345318039170549376233297943591057114093455504195628030197683034197529463609175516199386498218343444556440621085823216842690371060,4277165383049748670725975678744726382147819431856066702393937490260911894564349680452402004788431006339931464819379969526,1414231471085017949460307690682855260103848082842874246764293691215912271576843952389159163353352624031206722752553176195912930074111]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 24974465626909768643670058197329455291791985560804298961106831934101256071158460236777051885400293489094289094812718899107460690740557849026509889971621541354125021828177916346772737078520820376037470425854660425266401138323352639927028512487344513513023366192141216128118434928973935681866837704957044856648170104811423890651918716324400927088079098897575245563748813681989107438052762686689185958470906310520774079556164913767862742474727036955426579293155563757951575548470482792900847949547391452603519495835434345319360159555233317731504787602959700115333655705184533522845492013240326158517501234722057001201387118488485830436286451969263770024477741472576122247202028525813198554550952407272368185655214209820503776448645349257124736626607493779699824525568881179771484554222784312290606870839099857300242788349029954641350692384932311078941672834334245742641770358342575020143451849273463096937401883930288532375539206823967008857847935073794422057010384977993490605296701924635898595152857014570177431469054266742253676304212135140922131608049460733649090728454053299934719729479490038953397836639121920742540522098053338078640151123002142344272610020925804733460561556181212708318043924081165267369324139867454951640598856323977480763919546128278422097977931616421290615485079645522908004466922373629320949434515323114031705436086052953041981355173364128365918888377130435168205710595955121556371932363362764424956035466033236498355447659815204289039640973655267447719052748490222576062998082675257692932581498174186935228530709200396506309987903027503717256273644242714035262051528334433739832652273728279613416679973008876619491552715101862425933030240565397615817323669355227546443837965730565858123045350344636814879786622656046667759395300654413336626960460960779608613985938706658540614468429329074616039607521890180478558424043282858112636625749629151745142204961137210120294636042504991724058223484810190581377212750759549532303784148692858656264286621778854902696190108810308054845613537135211660406124565922772842575789988118041758770138237481692057493299234971740690580867211916564102336624444626661932501220541987798798152379228011862083903484232530100237078099862895235941548165046204781652051694256870704862289570763117472934558427235263935828250477702945887120080211041203799276618830801008510975998155029223033019026575351804310326512658828251090502794899995746336880328730445857220767223776158166610455681574322884569862627713767592273779845297274051127155768970460676923461257867671589846319806198278211151410783746211568708716648096884927186630328426182316322569673691065183915498852250279205373797536816127629808681952731849474887565414729429025767668461927326962580033371553971029647111216578834468708926858139019330611780153958780399088236910647390678248980072604424910959090107701227560852640086619846971588097729632274212237472834649198415941676696273873251637085780623917903340729901888449488944945520429574428892385950819106537133315887068448999205342928683466319422878263905345365480024381888619221520892502)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1039013190634625883171482544514733319426876213537131895238343913941815107472836226386711649922,26936258217225494326579274665303816,1039013190634625883171482544514733319426876213537131895238343913941815104668606848218211393427,1548334354250621674399268147596944152226225779989362613067407883750375420608479801149873037213,51227035617148102541669270231383326814552447500831568175833001,251787308693399508686817379562502014551384293899197616393203883995,9244551933682148928286625305112833610471177941378172264427,12775265998220678804257770508992953493184820728499219537901,120970133408548960265974869005603708924,227082254607228430217813021372006233767266892300755211279029059756303551930367]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 42435107963745728094184817730246119026035801045297709251697426107247116437117081250202298404348746252303489152799309854653467063093584851409769434599053049171993164289330393190656890146266812129905786048230836736421043245527802628697078299790803187713851775922711523442968245412314554551192292644713116190030059677208221686192618771803327625418322162924444230591563199778482340393868091575130984700252019771732064732114165810418690979438817969393895448639646924820035175162680574124645552582328588313982769555437223943218214006348402439556511730963272093472215666236088407126070092679780277825427661700634452732859225865495925601130614563134747514676647174641518796770294315013057096377176387426688013392963814178576185332735820556157891675415163212973412053006810338827242405317461198638196288731372558712391136979866986724276538191261589931883352486619666771496043543826209324769834320937749688064761925083346344503223018476591183288459687677262930404585729051626004545083328662563274555403872993075940527821185936947972475802378973747264318941819342207105518150580658412675738943281923586686576431161237765807697952716493101645964711568577552463646849164672063965994332918666636427168439738863495930751595106381492231265609613185452065809706880673426157068433662871321822630745950927978371873690883920201168570487945206390546194875372582473273177673460372996784576172892130244588620819069937125585791831122328769956052234963278195634891414900930617178114971345451840083406407155717606067069413434594618548309114500448558433134419116250264378870592487997635950935912209729044653048416472047539747877289025877700314743807507064610372954791506794637069535348311636257973528844326776024996355927670871444350688694941365090423252419476121279967692157022572118028617976395614287112365963377542579512203625594068659315794493845215444186602892982182136609690211420688464293811700603956777617730830826140138431485599134273796151653143591282674329371824583666518289584676997954033566739418005825156714371474286919848459129666703993813714477676259319058627164326276332954303883668223699167352026961532040532259031673374019809725739616321310150711141603751968300359263261414535260939476210398146079985873611779216137294207260288349291585986738605228688200428448976299816869050269788428928372595083295347009395453106724169221211676699344908680817528234217892765123858629197925569091300399630386136051620073101735863062883851223880455742977069658183725812076486839821961679405221973116159880784563750702659004292230012294464346637102598148312968791610039852203227442038580885523903568255078028071437439668608214996617146633028739726767789261912830923000074149076974895169628879795820063518128041113631693483434763757494933931813566803644215350374644364469734319253489988)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [343615579333458902830439810956124037187,238742839472989653242850792168750722318243451901478677356745599026958474430279952657555685,126832664872390854879331365297208657156601100285294420805461903557350476644117046901186834,63428312160313942256135853632155454075991773857075858598846131109864166423101614141822655872142938515282225021066338281453495711540953003371629392896284,22581427135289880748324,362783067072742821996416733628894856697682446497835480244495521658356029104471,1306769369710457959676665859117452083863899,2814902813746090523622507485805807757533535,1225158100005779633317918252070759031120234,1633829685685130241993055846741820877659292263325835803443558628701899668044675965378440372592,108522206243218907575863022613263805951029793005940,2941496666928071542907461542302,81210194753626996547564076919495197712575299483407492077952105614173160374862792472515427354468786678,1344035281526684964181045204977731243436155983383503359]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 245974609760761812864585671306104353005608377849046959995600830946665888896467205214458072657010457162872475351423015848364112536039177908437578207167430459425601191875766889499513029233439775954966199844126313176507275443571019273251226504160661812653497634544394229380948358130369926263850422590716512661210479854312691816255030546475489864222693266270343041208371020704239474316319367411480529179819856749383268372372434776445997638213248726836186893440271439565942560903584692245610715038393075889860952038519166332661597518245667874220572820575874567224644204124400475304045789077543551978082488475953504324248003993317662808133774612140629925852675129134895762487130978572271281322385978477966474364780169193127986751654563773878595746501435409712025755827765883066072588814943187711465568006993713320358441929948349879592810871933169589639261866041661802462443451720898615022254233666184224007953867586568112511954787779326629076569108030005245444283091180644754174909511255188429268723817519927573946922669576193017353309413860285525303829863853650605289206855914637693329783100083383236177013713190829829157948267716179966978428013885195248464179626048328665533301487210808398025048499757958994939603122337032734205811047464867408013206319810760611954499046237424643694348307301943785565294069639213735539605092907247170079968998786365033481984168169937044726733922289126232241053800247326132791239170365982445954728342234997829384972107713336693956028652683693902057017696140693428397310468363017811214382665276856140398144553813436880735981928137825679233458117124752016561922493268646317650424940088743507131606359053675296036917947756994954540523038821012643674437832155307636204045039820535745043750116210093588529194456436058182865910821032057633545546274474292853103692495006529940633097024445005106889222602346961707950246211720898075576668309335667939669426419160512921823014176469755605941567975548907185519643165432535477726053145652986289830546587353627631510595867563099010681775592008935967490272597615755709785117151233193554259812191347119828555403202069109354981320531250248078249330112848736544726267815198426362217070127822023419987987909942519685981719891504442212650583346253629957614173925068714015068275701791309561307786105171017334959744322627037508021674992949032589898842259684356055541672385726409441507178961325601453022942446902776434623471930270387777765269578986917999678423483905279811917147228809094516907283574847972829205207932000276748125016100065266084922439576689753547703928152191349646885597916388556820183739526477366124411921460167244517225675071362335082238093614584711635346009887201977050892585176375412223015036040640659752818436600441460922057876777934254493229751801373918223294734345891555625967817882682233627402885118399024840288325224529612341842388857167511028560)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [41945241321511058780127383565476477,252563705030939839641123597313348870898,1256646908954332453994768874525603949626943370802458888010800098668478517257125234914995148169206315885399,1829457251525435456306229573293909047372268811929168000012561894744193406389146960003726844761,44542281182464305166252634697540447,109371047835208275377402081027927807432124284237299472970606909485013770937868146838335378028990309216,153389468671466389930313880047386032748276607966838750560851683700892454553743620207709713600258515809,180786690887019920381739585985157636962,3268310416200443119517873316708,993845963730354090202053799078769309551193163611349861,2177973983284185192088931761632634967270247,12132972043740226352335666283631421527484015466,274537909001238406773138502905311165593484666906890338692780415983972547319408987917951851,150928844997184697056643287402688783233972883127030556774240720548182972249749032024917640500062102386,24503042583965442486148619364934515,2177973983284185192088931905767614252426100,5516518345920857878089835914104,2177973983284353555562970637712553850807161,9927283403334457485479315729519979272967329206143429964766181821234690133695943289180055111380086245706605435,67495500101861933825225686743198292379641700665645872300733051766792579778561541848651869279292678477593365193599,14809491584477961043347650910018142680681390976,281815159173333524528423103432633000833,353595011656118440685056017081438380931,10294117756187306970297773561258407019413622867450640081367007800039331595632063662708383781499971224975451015,18724300374934862052040267787314565786237405854780964529614323771773094212490256213099473332085640,1142339819045469264429459442168830799573403146899662214774782028143606709741940426856897551737922130453387,244597423605440923148148724055730856845,571203542257706451636722038183600613688443590512236901365458621777090152128954578253551718847614428488591,571203542257706451636722038183600613688443590512236874425232584187201975976784444293321787575094044894096,571203542257706451636722038183600613688443590512236874425232584187201975976784444293617097629653876712337,69726994904505182084560795676709059288140086732450790335111399436914303678388172771013040008564155282,571203542257706451636722038183600613688443590512236874425232584187196658821372771677975536246801611989907,69726994904505182084560795676709059288140086732450788507253092750662273497202331236533096295644111764,8511596057678855234931737753504523838884287931207372268492441825127639922822729606827284765975445,69726994904505182084560795676709059288140086732450793623490083431445869636679046087501929055059551126,69726994904505182084560795676709059288140086732450790335111399436914060319188326039817395524855767959,571203542257706451636722038183600613688443590512236901365093246367757426399502697084661478830978103354264,5871927660476840776175338214011526169052894820798227369208078312020565672013471175733645843114761357229138841,571203542257706451636722038183600613688443590512236874425232584187207958070692757194066340883251809330074,69726994904505182084560795676709059288140086732450790335111399436914222627985175266783259088912491419,69726994904505182084560795676709059288140086732450790335111399436914222568561634939059894284152054684,571203542257706451636722038183600613688443590512236874425232584187201311362786551835385335671563904721821,80118163882999174201017770144614664734066618838254083674042401126236375877745226818940965150955602665509417493406,571203542257706451636722038183600613688443590512236874425232584187207958151802583731898618327737179415455,69726994904505182084560795676709059288140086732450790335111399436914222548749756540981836935831069600,69726994904505182084560795676709059288140086732450789969735990104188493027543947074272181569361912737,571203542257706451636722038183600613688443590512236874425232584187201311281656913419450452373670792897442,69726994904505182084560795676709059288140086732450793623490083431444977171038776051210660587600192419,571203542257706451636722038183600613688443590512236874425232584187201975733355898041659660103848957158308,69726994904505182084560795676709059288140086732450793623490083431445788586276048878420053314760713125,6752776713519262332034817181859921532583145542810621448585423163157509128927127029940533388800119429232960422,31072737616548725732230960615028717333103500097257615884714574313666949372100864078981353783364124194357547585185811368354727,40888108580345063962351886255845579028784653185412772403733525788745493342013871159840934191139571672025590244264,69726994904505182084560795676709059288140086732450793623490083431444977171038776051210660590016111529,571203542257706451636722038183600613688443590512236874425232584187201975976784444291993585972989132907434,394058394784778482798005212358102404111411727335252611961262715142737706886220643964924466640627137480269925363852203,69726994904505182084560795676709059288140086732450789238985171438737115055339945322650218149921792940,571203542257706451636722038183600613688443590512236874425232584187210616607823868960733113235359762850733,69726994904505182084560795676709059288140086732450793623490083431444977171036358199571431329250780078,571203542257706451636722038183600613688443590512236874425232584187199982134790766918184230262399517696943,8141586158628462313562397142892870903499510295450670441393,354246563187936337726579473214343553971,8511596057678855234931737753504523838884287931207372268492441825127639922822729606827284497540025,220660528963983539463371422983892345787,244597423575730362204741082935174013888,29858083927747388247497743443338178,993848156205877428237341806108847068824440280237319109,10544760683956446600359651785646172959203456650060963980230,29858083918074653525007402957972423,993845963730354090202053799078769309551248141340222409,6253300246236888031404514443589907530263771923746470241229,763342315214360377323140839699259528570426139154588633,5376638963953903493568410198218205868044072890556231298725931827414043780632618912162484935983160772685030246032229901275,69726994904505182084634910757439946096033429339205295199531612444001906174743554650470330125051339769,49476678865281910655843588311237147177310644745314234370568102066287813631]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2369023966501026811914828800199563389574202689051373608836295661895541445393408752221753036478208395542602416336299627982723302616914520995394380260123738391383357493656100779925453677749147512549142354803703954600145581161829874656687807373647444191976841837098509688270441835460013687140870341003768073702432601772862967072222457269146705302702506401694461828669944882055575141965261226257865767777878922030001554597444948048209269732797569336499673827137723442865066646677316937291545514688575985129380291227824551826232846322046813066469509553114475824531659221122429407452363367531660050218971795477806096220175431026912649841192449149207061771348132304294550266615785098253169936317934514238729712957778325298194773323612294785709071268098733261389370012415131359778630512829779695207835323780669387689986975890284649016688750174540905828580855790622583274589381304585341879049605728424128424501620847089680786078145269898244188139087757777981652266998954847696523190314347094686569139124701709946857189893324420556480160406718915120203898274107712972586843066630988782528438901134398016715661336327096560487463126587724911985144996474411051508245116910556935693173866566728524305737945976657558725363048317755905264935476861666313688622204503929533643342488748204839640554367532617644669457773602521515149001769202612718393608686995796679985074862224544728958506092861541894077192361796967556350916659246325394342798782714984362272093382931788374845851459340245163977435910837548128627893843768770210533014420771696048199583692778540491526296146526153617944764763929290143376554910716901699351576932878531384717246562215126985466257171309010268952331124171480338273512134781599535589777753462104732109634105021724257889058852639628649880556762989118244747653124645899942186295548611578522595688335667411815211973915559299529892508321977618022399658251995994439790081531241722973218861790251365166753473361770216733327242872977191786361326023328594781025695743882730371082360303708578402483866303085251392306063728224831720357775298279525484498863795239610030468741751257675211218099537243571717832867193577137641821981683655861867150843792676364758393323261683657946989095784846626189539191143537135836500917047059443254901871074469013478428069391184887969558496169633703516496762920921758130541524360128734144789258501713959162186101928482348113504500894515541793600907322146870716792183522577510135775953827565832975149056582000792995114040628430760145335202251079507107751930669092360182201385776086410567826399151504988811635264089395244787566616055414428559182617207194279558279820149052968189495651989560798741959980869657369703082264394135019714346580166911689469928681110516216032079458715320530799477070411676011773312046887734082456332098387523116667270879828294087588588408726149176696682659364590674986132222997715105249544578966900640948985268538018165517870239955805489351105305204655405694554661183684631506282133674787905248782120081638521547147770663139362986616492152932147653850229118342371499616550493517735072719227118664610529512431724373601025120402458418740)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [348932166708926524136348511668171514890,20339586459557608527877213380343487955017933835,244597423456874818921163242316311602189,244597423605431246723482811881663931407,314022468269594011359734633810051568552626579762031794179541297643216261853332524538176675182293054029654151626073182,8141586158628819130934744450660123121291832237798642000992,69726994904505182084560795676709059288140086732450789969735990104188574147278841366670835159174063258,80118163882999174201017770144614664734066618838254083674263080484121063873344841106863254925778115780911604802720,139445778692073884818049248311624853463547175306746741485394830087429413312982508911318997118687290536,3169277632975053031883506984106,126832664872390854879196550749309716246958216707217639769859606137989781997652489044862142,66695873811493498059393455224436731883965214737074949441299648,271180036964486971459933571157525800129,212686865177187307444816906229660820674,2482854357028789677329333220856673905943748,15482503036180302841708908900434796573248615124438817387855567769005719304878856185029,571203542257706451636722038183600613863693117277843562134345253027176857759590420956772606286759247062237,21696115886713367581569410883856090192613504910596813965337826,26936278030309866492907713909138660,6423050210509410666701735927300016079986861285,36429733317878731265539546783622374,36429733279186757736288703329314029,3327632183596944550135855996928330754479570785661672620512317345716345386288194804,122767958524504223110641641851366526957396681607406915168067596290706129126832593987502117266089157881,877076629774086410166747934271788569830662515753605264844727100666,1005746284689110764644158500572195034666619584694066969280921650794700688754061332115664720516443787076876,8238818232178594576157707381422117057664019497545484452677612235394182698379634201877770296686685335956071715,298426614699912528694222894028328576338,244597424645315393031792215828788061523,4446936935968379466118737995114,1005715116232738595722376144778147183431906177312812990382933777574387867598175559144672332450912092136825,6770979117944948808726780004969944249845323541142043720835494771398737633537396639993261036382404471089636730,8238818232178594576157705499446798184493430573521448126293239976697991233261397158874623553199765859531335163,718413193641808571730220225812751752483471788406482431]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 42411876838952162733769588045375033307975265844706100594480677870931047256945160262647509742930349911950254470526532552378484591409584620367031186598316887750022938435985388014238218857397691343741949593827036084012640486011590927613783167383842933107690021102784860830277286466349377688167448060354794513388719877302645023250426228814049045915362518512246829075238299518342463067896689580243913646893508477267939732838891721050678976926222205739820968181058809594646080005739976581793258659979166772428166095481887429765597710953902992104281536709170193353598260844302084289973909037164843168551105769286520720734373390204528534629779833695476589834518683204462436583164020041214132654528688060764694598435503543113506610096590321368703472630840215750693018547764541175917900005795437440705657612854310960479908062818985928282288652243920524446667235477780389090340356906092496374681287784126333476361553090786371669113818978798433089058935160091702011014924983652820498092167560085322724717330527132103507074029344925829150460766399697110373412690120508988435802474906947515117676754864855190568155908229097116385645337841703118234223517805090690783582915886692951991291274852240209026270773545812325378724326840431277993625725800893292273059546687804260001098067314198782658647062064324254762467737318411381880957609920320520288645976456879023180748090271310922396934635270498767415609191792946204679745433161265737618850735074386029227675616500293848388028285844545321809678628947583322635481184715889789996408910602225812715585772996253897248221037436265673071894707452894523330373336741432573979995517284183240798712038139675375485978531450081803619338860759758336284812385827663830705441593279393280513125097791652913850225169840761753171156536170742689577345711479963471000485664190470763629897703942629775010049708262806175189610690265319073264643263799208191056398682656034345448963940455951897106117283595763490169568098604765902019175694029690627062428849943826902783294447502324375932825058731117759867585342570922543046868146171335891953965215819749649971083863251742409458614940223649679542749049508134121814769294443987859617397961755224076047661015663631482492585048148692143610684963520848280078626526560742974027748932805420263359090120124677345720278930258322209989877923813444993174510211423323074652082848618986644703633674743352770365318369847663148777508276132428248172571793171942807933836721325817421394756063642478139278790532247978056613648469344585036488655907120540098447649712849325400149759737042389940297581759965555315469728595962444485798596523793532605493256568808928295866462392866127143571122394613024290524230298301512511254190923639725852713806171607201861087682600104934499881300042569141676202368503788249669388153275464172932460012403242904704487885380222593285205899141362474921792510390518714143197922873081093332)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [8238818232178594576157707442256501733691730426808611218837338614306727826076243196401199595710224404872013692,1829385139413240896323943424742370898340426662516784002880228575088970564768556484528454084532,2009122807885328968551752281799727373199286,1383005125801671045934714585829428514612259402977552311,80121723401813177664342119824998563568818219134853044430838372664294781488522348405301658748822310916373266671552,122767958524504223110641636424827172641578988566569201451830425174228310299041825045114961220130154447,90802004314046093708453407039479608822239923511110330009167825,7400880580774206415292621179706377700950927810281824825925593955837911,10705479349062638063146504370401099378054309849,8238818232178594576157706956529993127459528886377292715317437787652721385218602698189336968616136135720151019,738882773272838685878683889464636461193111768655364484380338071540,4446988934537819802927776245751,75161950513327214709177000130259352691588967411480544128655500309370184377773344210597008235382562519413484038143]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 9783882591517378665928956085148368846412262454495843046218733224607153613016441251080451702225093348830998545347019783278685609699171367598273625232896728616831668739421525639684436697407099575716347332762267388697874001939643845698748440959758613667485479790011263015403606128090775147156813976452157495781939407046529328956325791767346334490487840405223034790982728432588856816269194181202599816667419071238401924007580138294074615484868286763034257513623495754051535206543273965726648664436161743570252803183231871398751133574026275344719859466412258016278478999861157811169642901564535124406449616550720021784333779154552867851873298742892438401745078074741394865220451049215358593126156999920889020757172381048466404307675729428522582941951718077039663612443682177169523130381429493106476547090407985683382262394851170818509601447033854972987868035468985058105593086385393782247747179627592982086153771458332970630524179426499807122536787851506289495808775873112414918396270187886596611171392903283370333793759303151962570098999982345240247835763371940863731199756971895552853028247958649074770180334463107656716559130393290868149158416177828701064547457496405764325514612178257563965248958143657590400740701435922855378058623687530190065668464726326568624831996046779431988678454786301523164790455525594302594947676396626743385170647462748199780313016668722396336153318772551578001337865242588195833032494454537608175302337691251152911850080743782137602381227433670399638436094752493739122791137549484859013195182551270913621241635892615229377153531046903833811146484806812630694477789858574755463016267289880229823469888871626812502010100143632276666542590982934417077815514643406050502970673271248789823714895760368267232423340075297914425713150448453881286583338333983142229076888861710215447795288042593748018496177670168944912703735075424739078878623196801224914877211873445758611790219227980832504383769961077134594146470127095571749016702462684737154964921277177559073614113111174818663509356782624298980007072105453741132387123192478208339876367786033332880732254211234986019830906207249605518835587633761554786126866334362665191008327998240530965747637049442468507937415193128220982567455627978429413405626454556398997424868472265687723488747199170702902756496433578742351874853109612986542978510174717552103801020673805680587496343259758288917147546632992885139960203674956425189523295786852154112301267488969856914921747312949711199049180486877352508722906714774616617612771409335111508396934327100224602301596045027231886717259635880298744091805771148197354720728755339470412519890440462846717718463613556620483163350805816727930461916727531162306690212141762888731349619157610740785201042362109645338866532975713954752164926933668699856456247831627435808)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1829385139413240896323943573036890724344541679210703368046773181511834839116168582284487797147,2009122807885328992732187135475976660691356,14986323062073269422685744535489502399204775219337494551594835811010132713019763797732640287730112,1104537542210353857928270353755960419593585397139548629,122771763267713716387226379464379276692702585703447939672985536315234989547063111399734971602596637169,13312504769455447481611325335688205652849351605186864833254997904996179959358271383385012738081271489118541143733115139085432305000349943810083629567]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 11594221325973858912004664303176943784809487418434613396096756994806610303811774038718209313686845202135502541538041423729625075319720580073289175348729535377623605326340624472867405267158784463097670332090428200257092934582484043771775461554198646937755941015975267346378164418854430912330501786314314071901345946198684354534238885075618092028971684759429877712869603805160222130820502519697083746903549806062249871650325704876161353165894527187300208886133654494317143131252534522847796823611273285000133648127181132037964998135117419643067244821806016240890278840671898137277038802311623575133282482035880395417207235034640159018882595594616684775059867503064437934413881652632272806606047101315230012997366885794699844406019356035613172159600450892158466004075999493562071126347676825201922477023426515415978764711220545477100613564242645928364384911823608986836678557729882509998758824059608383183442480744409103288076762962739633044648409340683352209042963154850683607128616829598888161516506395994909475068733572169047529210088860176203529137446756834540225107400759960787592410438389148421531170015489433173039500823049569219013816710951440969402865463401852999236214759232981873048794325343996607260485386795648041508388577205058796683868975142970159398028454376705350897098869272715540942173617227924285064589719040633619794255773109816371255503256317203454758553795366883098270210301011376167200025466133082618313152887431017200102310762294746451190364890785934684278320510975187564731958326602592418319045608005898262561965058899957005789098653942865180833755332797810133963420658062611818681126949291335929146514988053712140137533451899197796401769508534816140618695993394820500951884972050048006185558426190601420336822271346104291242004319056665423182042670815309018609541029605738746710811939033205092583102618189346742244537210587084872500827725668877107509305337406507175612567032816025393591456537544387759715196154007303844551891178021770450024984401924336951770092656348357810615612966403677795580477459806635669266850451707315902767391453981740428289040721239515353707883857055748258391596697273236359727130041543534493984747850747216031184990997045854700164662961775712630937882406163324887946946485838423913587431083982539333730123345417005777955491313549554073786920900185724723453929160950224250562319031965440636648573576957079018510268260849022012866606184655486619665230956415591637327640568050765506513701000404307972598392277103731416937796510682162192321350902225055529061733707718568478538916479820400093294755397968543003880614616021592264475490168631758806761733917312890345911321965660782054081534790320625752506761218810955933565093803893402253343197103097114138008181790777004554360823157742552160798750303489)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [22149282682605386001565869664709190,69726994904505182084560795676709059288140086732450790335111399436914303678388171147537420940421999407,30506011840787714159045607016868656,126832664872389043529833102752785719607347800917917873158218497651285521597983549247892273,44285042367278176513234464554308454184070196008997872523477378326135745330,27259962848026169781743637096023125921792189218353986782892379076749570588780624194355,1039013190634625883170378143738345195495081711265526905003996274394122201678182474450313784116,1069691426925276478632840244021,895967623866026189405061665709234530273941505544953961984553185351781799714075694198298934493551261756214,895967623866026189405061665709234530395269493471922668391239433652776987216597250617084452322987229686583,74375036238680084283900007459752630945849256359747910034881993355417914053751026146697172185059011384,74375036238680084283900007459752630945849256359747910034881917118875443805688471391847649790318979897,74375036238680084283900007459752630945849256359747910034881917118875443805688471391937741576760044346,74375036238680084283900007459752630945849256359747910034881917118875443805688471391847665186166123323,3763492480380742175149576858428,100895451276674103866916596963553790000756435709328110826544461958138594169067639650635961101598174013,100895451276674103866916596963553790000756435709328110826544461958138594169043459215782284852310682430,4991224191936653315716782990215524783787189109547457568815125832034485481692732428930926639168946939396991807,7339766774710486543606265165490051987316850956314916993456287502879609482075308149100087500647328908774058816,7339766774710486543606265165490051987316850956314917042508117432001067706248337604059593166944002218041387841,4991224191936653315716782990215524783787189109547457568815125832034485481692732428924880681833242892397816642,4991224191936653315716782990215524783787189109547457568815125832034485481692732428930926639168951338517244739,4991224191936653315716782990215524783787189109547457568815125832034496374053491019568754373997675920461245252,895967623866026189405061665709234530395269493471922689343326906428601222584623012437717822110436165790533,7339766774710486543606265165490051082691275117770067264560217427168581219411122632224299498950945892491963206,895967623866026189405061658298541040116835976995722114316201013843419237841802162598092858745578858851143,7339766774710486543606265104922457713750608113892014563114553430139197069003731829131188423134853110450727752,7339766774710486543606265165675324758071770990939925569716687960881452521648678382012857868120568235754105673,7339766774710486543606265104922457713750608128702559964373810627169889621794883960548131576120178983401794378,609280296867267250453708861110293552708397108099054879005752665037827635656209861163068262039020338522955,4991224191936653315716782990215524783787189109547457568815125831989883991295671182647855202749764199285631820,169495393450277552311563808026006039373,3723869935315049426203943152462,7339766774710486543606265165675324757850861196177218067112360742353773920578433936905777541200232332665137999,30830500683885788242436133569866576,204715716399246984997026656185748171601,36347989618888102773586939058105170,109371047835208275073860066614896793261140291204477879179111076277047849206630614444234388415222754131,4575714142751846661379519195988,4991224191936653315716782990215524783787189109547457568815125832034485481692732428930926639168946939128556373,199442100303360625243292950041726181354894075113017065849556990176450557346924416044804950,4991224191936653315716782990215524783787189109547457568815125832034485481692732428924881714922973013290888023,25962742176372263093368073793350488,84326752191329883345395732305740379910736278601041501695594153854706297011587659308576426479257872073453488679769,20690286338072728018798954493455194,48102831394626279638428370649182422376881314371979078608552577532072473985134355952719853283742796617989205633883,285804709201811064169026026941120457564,285804709439495551711819039728194759517,4679299418175131251823445657164154375446991307379436020784447538062681563809008452725078517690435885129116511,33103031852387927499872723498969952,551688214137298088192464694335887894482595295355834049989194284166935739841072966564867606246545800607989326862723937,67344752702306895531306725382798763369601455197460910416134915594644149028459194389548129385192219166037791320930,4460688102808745235149595802857950492928093028,8511596057678733766261974611413169838057664515924683116177979581708687591113590250712141047180133,84326752191329883345395732305740379910736278601041501695594159841017003518966012270869501285153120584153184709478,492563410275764682195801440395219854903873276186996580796066309036032435348678353033389249673007456519600979876883303,5538208122276341451091374114749058246294937428674067680577541448502529721123683217857306612143178617399542929861044710249,157130338433506683903088477199329891199830707317610,80118163882999174201017770144614664734068054482377347524028099204135149212220520982218961652390224275994589637483,656327998529529235054737573024683333501473741522977453457755350026128391190499789130672438111597370134088598857821036,1592403594503722544380508974947903811350509427505572722,66690577303360200516638482261790904947753847081882024176364403,68544546035089724220860566475887550645318904395565741344905877273218209829103531101010764053219212383549002263412,1039013190634625883173360075643844699822778928552624511213016716145082935678316785017810955127,669741501215052879916647627000404743662456,895967623866026189405061473024865659620946351287737205510750403744233308247126716799580460958377314462585,121319087723320984968784310167092935301088325774202,1229689590450519016778120624826625053746543373232968896918087141991012610103540020590123363357043396619132,3065359284055871379528296362861556567109854061060004359037,8367632672629459167849219804067323288767096145467960352682893672120457964012309326119236006628775965740149630,194385427414638031679541371719454257294722452237183,13045140875029374798484305082774357634208591039483286793088,184143670566326410268722621802368100733879349996997922505072823242951084660820629256704847403665663292902141848828554402676714369,20717122002939042321342675444483818184835072740488442251216121792867346608032107680007993606713526911216359629001237228581153869104524162,324959252949114702257450984810251932296017902542113196525015152464028370536679562228811504722485118638212256259554614285218982787,4600154732051777570602474654516359821027272489227840148990010133710702570914133096144119359634916801676928016671012563844,29143413021605182280621434590544091619360664612805238823655726375153315169917406292869,303082807254484882779267769953964796806,139213606577682076026877718164925830325994923633544,25962752094399687247799226938993547,100895451276674103866916596963553965243702589427206011773576920543496554501485902305183924268157741967,3238213283663182328958874092764932166735801545228180223389794303425309244315071356818394853343736508722277122938601843614,26043505326505768456881824881748896,609280296867267250453708861110293552708397108099054879005752665037827635656209861162330230124493259516835,12972589758671787959412908022800076551358986411636363996068,29202631740251898825675178758295158196367566179449130510166806601938317706370290723751,364888339037447930774478480711613066152,5890275649404761348268224781173942864579267335774658162632553372129805147771205771568099637846668366374349739,30830530399283614961624373072931756,203420686194638916944743542521382835457410259284638242813044517470470941092609615417748399,1633829685685130230231596365157729355125084747310171086906124045836948394045595440953083472817,172635677622675467583272310323559173351649535719677899738564612467352295586874460503846998438597097557761475696871202510205987763,719027789233979656771023532859053935763446902130836666394967473974492404567904134111931005421737235033015,1780226579303185809160060931745369844036940738985297271543696912970623892649952667341587685159610090636281001503683951647129793047519,87771980319075227740387284689379107115659751584301913750251701752150076233194361356328960389332184058,166736441714312529434604914151086525473500771823675145437127202964669212631535307072257273506407516523215560580656805378796981792839070493695]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 37095538626889124579749373083486951123349471547962500838492890282909906256882103221518970053932937119233003478897778649144360593817959270643030578332261593549869585490825365651282283318127372729361755820370736979175307431513551469676825731083957291090564049268958624377071245213196742155889433170581410986112788340322694881614874428276855561309052855803472238493458785808262453471077033146582564868806985380801358439043663469789177599883989110151507700056281718165890041757037577700939076768447998177434282299729582962566677753257141641692060279402876003194879591158654626629165622106177849573133326069580476868391454081602128037119890977225119220440309092246481564931011051073441558744621773124934658974527477850040213096363515530439859607754164796139077392776412393632313239631630917644977999290362033930123676341066400156424199908483294189935379111586975175848090986987522570542254752538163416358685060443178471377672162282375430152556043272830824729975076466062568211959352885416410360124810867928543204538374062138342523018884566130894539830938415002059195155639231181228486017395120167331495474616273406304147856789705679995583183617504527970283340708318834333102853854704210925552864479729358168955728309508323710003819888318066809041791260035049937505283855833405612818767010909729540791419806401175874903754455100527475634104954393801853182355194726779436912298996198676913777894706456924069968747933263833248265972476405850555046617958090827573330521827910088817188850082349800599532458532279855341364261352869047462355869207113889002879383702127148960741978343259021278956934819997702319325379554556376305178820307959927804348647628365721950881164131405909161882786157808700268314333960338721848522129652528541222014276407382796446955117440682165605034677683577100713144117962774666367848658190694398600033955509434748070160012181290130256929217176243971978363899524546438269796051278266375190294687782937987816543820249628986848937953137175680824419541582914410342423387975452455290343964871046955607019340295803915625035691107047892774936628702812550958416505191566304943083779404471488925273781661919303148055417467498471466913982623690803869579835242592177680793183053524076758282707182390096136317463570085817827439978047884375938583991810663388909989275989452597946031672959121833899873545617614206128735691437026211425786354320310113712478745980284709875603858044391161949317256857487496287794901692923290662470837528979316181615837821525945444737714171404460140117038871235648564846087233472879672592480354107962116160418251417708605873688491997948262060685187740675534934889834707799837120515749300915260724134365963780731588391720557001278932566725423276660128597180437036140904264001157172484300446790958865581934526316773881891150026440601847072826973054234171025403853819915168663189255849017104079965877947205923341452849613983635341138604825469170980184097566695578262231829835959775173341333190618075513677343966228815133398349239866393401729304452517127441414259232248832949392135630383956604349763135675776162611102163553265576996045877559282748108260416262937959953774543344167116962006070417094899770455724853625092815750338902972725972524386002884)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [213366083034953515055284303028338437206,4475533819449107346142040647921916456190194405046912484775686104526078,690814674268660637495231935065981057138173867277414213233216952864916201640820390609517729451974706088906956067679596,1307903929471612458239221773394769648608170928053003168014073122101553616139076278209992568220,12874099989081331051842823620967252678876328277486962027960,719027789233979659257761450398006723619081781072570697313432204658975108773231396398591762475699446853112,5890275649404761348268224781173942864579267335774658162659496156196793562648174160091097413329663830865849854,48253138119923804965013302878479049487188371216038066083327204512971994305376441383456357077348506289606836203007]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 387335721983809431983107126884281752208086951217719978073673284563669583584054772522222303084381200461822341128798812353363344550349654854892404989492193910567393438280157335712068668038528713184638467231010770587820977604021756961536316897989535342147476234121516728944178435276451395953606295954088866862497652770306197978980633909063914067017136481585297827987795340485982798754135515237451902167911635716306955182406196668872871435838163795642003908122903416131551389424422506960589794572378089305563197251070793284301439339124448598609796882649779819426187876323824311351010564556587497082820051107565606145736849443679438675017354857316874509585870516845848335013867228289085437493487886271174007616592378173025206723851178613550106658704365951171747922668891318569550505741297497373532462324611277026297234397593440148853913860611925757077816923517896847460610771768394559528681920498871196724403512469673955016581407408884424099065176650978029066779137288854392807540398844739609898283724176750334975613408784573291941526689133704096112248224843210169601757734631493656699920671305728166362889257610398767555267053733041076510553372166086771202468598446366611538555902194704506258145247791001865489374078017100331236971274750505003848095118579109499174944913495531036524752311129461719509611934713826229744964624628292874983282131407202288984791278648320021294319544145441442697904375353148917871648173782820302339654041047872526007606082382874890634310601562788131649994714859262508460320729492379179664526636859802846760823122569147117179411290212637109992896456267461356848754651795880269757495458358374506080822592620730091832522785843357520871059881331668761919553275156607281032899790950735635757512866261340385404785373630658499684859750925366733364680616687908747141566966246956756287257406974593316989482886538924280618416117427795126952316989913497713985070744834925386013909747572641444879705836063621913227841471495505383785498387791944964393942225501741370815917174703970482665265292645354306009086734049905019413382543948039739895198185546535634911739759008601273620088227426449960897509467113460521284658991290410348540570977310969318495460599289125938449203062829710199263922413589815616060356791404603494478319530112299554308624384366684375762421805256123922469722434523984560645188363711662353910158525161678726486051763177785309416356759833937671403089750735617823221966471243327751281713671009024024699399189031402636323863909224371278288117756012187862821491222384964889338065483745599403154000225705079655009336524248763506818126392411302002219658323419622937976240828022182565728872259789678719661057569860858060501664401313454686304615305641956205676796032246698011112558361533649829287275926755370013)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6969853816980220517797057115738098156483011480228276784809122610654728,5568567401268523104673990485909958346872781236294953382736731418260064498438724844492355544436941251717067326645032038278,7780118508980580294206898219389400671201560279552481514147155700683950013828119858635757830996976470937677754,151211763155051908849952398507624909918860826521635650685513016684637595595000916488456996515550244818,63737391292925448958572923095082940964893213625345656964932474487987519575701482893184016508230057394561842524143,4753998060147964943841255796720,8141586143283051938960262835896439505997388897312252735473,10294460437132860174341988849927333991388175479213123102589397930445258887550935559106954218660653414092386291,5457512813586125557664626640628034715183595514159250726986524171004412448840003822054725728486755865586176362645815406581,19489287279123253498065789468729050295222561862145428697885129437793953447959790202870,656327998529529235054737573024683333501473741522977453459563155325919755250484496484556246039434848502094240797536247,571203542257706451636722038183600613688443590512236901365458621777090151885565663008108162103583474561016,592299738460388206334784234727676196254660735800309739294744413898497453613352001060117978090711020731997368464027643,30830500677841897014108343892357116,303082807254484882779267789745174097917,42269215117471162128214846781698046,38944762048520955777494148784861183]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 4193554028312093282230175066262286686659329771988915413585727382859133017492035988757027015411423295859038117357199146408996827377122534447962606801482938541540909133939041780892805864842011441882350797740174792692630410954346901177237650146642904189273419917619615794653251643269495203499418389061695764825759836636761499839731728944739334536300976737465560308222719923435336016791929465593641947295860264085560481468792271846298054699911217442533706351237548880223919526236035410826847017364694671213384440053660979603727343814300749409393860920256447316369676548321387072169739422609997067994899953885234032608184651005458243970036890218732881325550075699661633086673526835244149672743728185132451616864402919381327774084390299835109194452588455018859514864080378753570054732733473650054200507927294930313842357268175901532685351261249558547833905492860946062888804873671051865985273687993131459479444932544280477818776095278606241306176342176876485573530252376599903599218462045396137950157201551018302046653007781880853145754654881223885594003247696273144236918311684054826701250990729589672972527676072145734188389607041693829277100601815324748080970759286740605888724438205700272809805395797964253232103731065597242289336626053745302054749773126415076276667417304265622923380149455647777496942148523337712107697716294631258957655868999293997462727285300361656643182355630677127289398510001799887909144661209345735988793943741947393480822767026759072855952079759019179963917781377777609318051293339381724642033320310525509367927917318340561620501619748619346177654515558786294670681924166131601139927359130321155728367098555208997247123990387858953076786178801109789100625635785511895740291225630862015664584739722504715881133580886506837922310885923610817702748252716208339194465670979660836769033569056317824214472083036214713314898565119996985126711530084186255576629105123247329344179111550742262536092237584937388844431425046681562679284932374273299974983137107055019740148195946138085155275294508247218091809850360402059325844554611166186069342135036630373572888106683338293066433306470028358219741423611600566980988726155788886869089480058545726018432178648851374563837197430868514822970470826995725020306191356400798774298473564380416469056033033354221096872385743364793664109038830515491347978456060784242588679245666766756943210497234889653913216744835975053934834458350869117895604868087725036449916838644922939698052089409624723974537064740608701615992161890471550399535644104137997712238937256898364466248791909565049747201508049911935421751220517446250819634065909513891178985041497804383833495669698698287322624712692178144626018954753200521901439107206578352777729202952752054488051302196564955948456917727101838305380308189536455310396541559241831221545890226056538072970130322450544079892792829202946478)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1731607910115337114888873967022155522886703542988842766440949387234670936477368029113811906562,571203542257706451637389956626952370216838936929301013492298718287305355007853933403611259937642441191427,70000534789114060435155012958277723020282626769445436258726993086925394722256669028983077006662021124,573444380992422383084789866154211548693926412216448300832470880002157598438203837809065273458326753095685,69726994904505182084642323261396730655057531641895135852983367669040891095851047965845507683765039110,69726994904505182084642326880120388685904774802327432937735865590579034707783073704580029121365651463,60127387775379220558132933877301211478945569317796637918176507495635040112018005067878678156981636696534998429704,70000534789114060435155012957394259036454902198125011097436114625266160692867597120726926801598787593,70000534789114060435155012957946439195637282628174237598795906639528551074832746493155681805422145546,8511596057678855234941690292983445883906817059093602528578158501902388297981098751774780513431563,115932800009557311150534424473793881675817116041843548047587252168162669898281978978092193252663996428,70000534789114060435155012958277696045525615133892657717179412443232395958966362596211485736496640013,70000534789114060435155012957394259033163089393781111633300409675503317191956341846864442084045205518,70000534789114060435155012958056840162428317092694745529586547628753960471856910226446284961335062543,7339769015549221259537711654892120685885155161563083215468858872651860373141098556951703504130912706151690256,1039013190634625883171592972457927473004796380788606647319049817916692273421419930251983695889,70000534789114060435155012957394259033163089271175479130319518966676756319487135829550762297795915794,8511596057678855234941689630375341861667605198313667675750270384821217576312303712020419307483155,8511596057678855234941690292956474418707887776489143409597569796336088743613516057914419712208916,70000534789114060435155012957946412225816985213081537057392793750232964824551652739961315560217751573,39667393206871895001380267216441883719746390241548747101715205933533651372754774197804763998020691063614089863233304944291862,8544987156874274955463258417650666386486866017109524125536968628477251304858019754107848083222551,69726994904505182084642328689813494780227607114428517949086586189334633113917116844923870022618689560,573444380992422383084789866151497229890660619290125960046954571432217626301628668184650955931590965964825,8544987156874274955463258417677627978055628932511957983160662762139375786813469239936898601955354,70000534789114060435155012957615128401171038077724882814440831327314654290672633371614036532662480923,10294460517514457854129674487452052674444568642436235302237158635755020440655289209449770429694297348992675869,571203542257706451636722038183600613688443590512236874425232584187201975895654805877386778154420865708062,227315350190570389049341933706132303905,29858084063147080044336211010433058,1365044731868317484069351657248773435774829307583803429,523346227616697867713295918629480035637900623232457630125087640258590134023998540269110452501240378267717594819702825,571203542257706451636722038183600613688448527427692439849055331736429620897516397367776206166861304410156,244597423536106608803632600721260982317,402582038136814802204471346,54458067392216438190131,895967623866026189405061658298541040116827749071004837792011836338146059584511358712710743792924405903412,69726994904505182084560795678144649524421496664522591222017563626130893717156825946574149840768446519,1069676919372557115727129194552,1959755441898648004033995616475325612906008538692747443276749256745452721790908340927604469821,33103121022758153324481315750031424,29938936276057447385418350557278274,8511596057678855234941690513812354224193345309859751554753038113899984586333053059064071758917699,106067228877151385419309299435674035805658289848732960367652933,1039013190634611057263471861898564889414778658179629275761366700079498830133645836857670905928,2572472060064514141069883708999630575924458765044322225788051630887061792723284811420195078346780376204210534636899643468,24130642357928786941123494534480147518530695266,25802961178856872951566120421354000109743354211107886347976134884895235207261175853306,1503459383199723122520992114596870392572191719530234202778446103073421264421107048510440714642,4991224191936653315716782990215524783787013860020691962154356945269414577615694495295199155227995493376307604,314022468269594011360836140666774036856274344915510200845224124372433786449746420508703225732481474034203847198618006,9048176972784568508932513382222624172086882228157739544988,12677796882912151604877142659614510784541454753079862047134,100895451276674103866916596963553965243702589108428979610512450658206557628399695374172402026843058658,249810408954431844614047128303298165091901197023385744246548207984626717669677969643276422775611797419380667984818899667713634815]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 75246506666822313721880731194101454129077064864964267459293511821876653175307644932032308599944736133297075351619615474605769880301125114947782595841285897366012603094013467750859222905237360236951296178618210050044370882361482738207059442314297483469379862117724302282517180714281751756564225610779437462764197145883579725729293310983231199128353760854946502336403740152204031194570447940721257265664023155595430788854998054955509213119884480597027269568597689280930178122142115186555357416769342563700688632038955130637108956717706442969583781900139821585946900215065985038283856395244995220892882368173751104472255241510057425728081366907497550574408607301241062708783422453205512496545696510051784308452976639760874634168782027145922091277731333444780510575495445891577073553680289161191519196320916710797765382851572457318437782074139881420116275408218028677978557561334191401745569253469057775941476667976339612336712674757998117713724134959675454658715112395159954799380838109759762526839683691557531831660541488984088050068273144171902769025237482972139338014105064919076692455701327913914473804849066955398419353696597399277572824406461588598195401049360957886672827094785795517134715294804439692191263329418191776117548966834891908286258406531141610386159963303457428745653678495596476136881949746399842798138485852598245755228891424776778251354317227185234448979767346987439653408148272015822200905338609870149173871819432068081425841028241009849761472236170514304377533549191040212851569786602395645503150714062632114995714038397942824376453949848681582879683723784008677936305778809166127250134644835983527465434485876325250770918020246596459017528165838098747406548516727301411620590631062392804306647283055481130175025384050414003737241714385240157481880393048988293322911310054187479364896357054689034939377257115479131342366591561824985786539875604735924613792342322182205624202215556452938579148174680914858428035339593623810093652820407326705328411539404980564256151688669957296085836159800776627140802534405632196382234258520443371673905607317394237530385909350146252283297201353537977702234052587458713662543040339129411656441258911534092789415247176113602741114333780121848867867924634563712708071817187203834785830638115921199480983903056051430292368604136961417798466734351380577242758518227470823527829513845571113742480355543539357563037783519589452385600539161059631621544656956329220998668780435554578402268558531764192821889455496595117339978122961228082573944896975007796554725416542185606648133854002347734849478954088998176348880035125825259572167168685666678654989241961822324879525708715595378360241423502131494473697462875104172628474473052908445363602851616717609899990259212532705261171676360122852648525070673973700909707652285785620606744340617537233543414740654974724170332920654427335092575763121512506753499803825538024082624055787955376677641389285064589960813835556381205097232611772302184217222838578115520896533683252970194689948487629994611568)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6969692578824011603086764611829890992299000620120954532573504866693640,188911932360644897778795822586231234469331730772557,12316339267172131819691967402777562255951394566391678589161030476377467022318881700865528408683144,27748455837436639403337035805307530,1503459383199723122520992114596870392572191719530234202778446103073421267372910363875186160284,45191347976164323072545285265437379,1503459383199723122520992114596870392572191719530234202778446103073421264421197124901034636138,1503459383199723122520992114596873204762874881681038095712959679484693623288686953058732716994,360829553429872948851832174269674353230882543289414808786713608388048185471454666019465236424671516670261347773200408843777061887]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 19180094550458721256964692522261302809068852104444122278567224527256740280354929831793446005737295972336652650917758635220381766890037356610458791957752525632508832116537895606978413370064542472842381934011513835239544334101844200145824892176975711873868542669461240479870367389145487023362423872707980470700991882307136240329845936994409466716534692852094139433830957424537701607763497863615811027456857961474531586737809419662745895561171522591898708032216583269791098512031056873060990312361162287244994251279481020613432733969615070078903424440539157135877642620340994797858664836703161798142147359699335311662187747045897470011577822941207793490380160400706593487308648849853754650696190201644518625243033710231363103912809718903309425576257987643219902565693471799721045528568454926865548907765753090099033734694083387278805959633296463641103130376171647721332189625098256651384619440347346958789636516104991046185590762300977782368677522086908332939332459291541906885508058959509037837414055557566215390308014353873318435785238556156664832034412684184953580741492578187192623341791000249415961521970462084482283189946407704642833404465917851827365496746135675077019354271098718472970804954537852050809693492755722752544355500769209749539129676018350801963508716427932041258708776728478452794126709186386344111237269258069339816830203910132377715015105430576346298652516900380352568894782467302117367201327305634154969750596790250746159660989406402590048069609324361115075747967617403373295888133724422506121593674383779847396891196086411629944391294627494815768261843124905384804689360076210662062212642242501050064633474026185707267994917470573070864807427577663677586692026260841307997678960006042112845844407025999656850526214733931574260405330220452946388503005677129790445828241380911429194058357442521713970175791296481758005512625081252309753945687577891676226183112401973120339594272279636873512059550856218329390228614678946538831274704598757454074621432788527100129817333924612834838087773109479824017632782179035050468389464202420322812524936623741463198004665421466016243267397350856287742941033475790401331408559624689857187871123022513748420328319021740524771805578561590103667862052469193884620432723484399378786276024329144453359222670664229698374964956553485057749689764646762458481669699142212582068350732974099132925132132792759459904268419772327958503344922661491241659458044487473394547973604166329406463966416493983314177235480938563752730230342811284043651405797438003961280440864608700251337010887489248780397827277853192047259262389878712204024959321984519497240042047063770851375904577366787904042992209558489613406005748356488871574579107275909374206976775080679981349732586285269649746563000899776131008108806021162656316797788367182288832392)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [183527756738247451479613295238875780343285122012968042331353284066579744192029667128095753,523368022165282605343846223854268793899895944431580666837784625252918767191626978763809176712961172623771132573627403,60127369418428305765222523738371262059619289690513045759366304228976429684269802410106177870788329300143728866345,7339766774710486543606265165630860595583731777134566808883990362504386692349233693001640567062470440123479094,895967623866026189405061665709234861733014032753285753828320912885105495660541815849563117852405931291757,239227959216143555179931105526773146106687206844189681013707288516990505915274626509321332,8511596057678855234931737753504523838884287931207372268519679036638543458423336992614688994997395,17201464199093058415306137727841428,1039013190634625883170378143738345195519601639919381126728423445916841424006766299437196227736,1039013190634625883170378143738345195519601639919381126728423445916841424006766299437196227740,7339766774710486543606265104781649105483848621060291765466039273356954902325706287507380441904001773272675485,30505982130226771129706851936810143,69726994904505182084560795676709059288140689383263237286261637174857131477033069135735663542285743264,4714342874379803979978128143521,571203542257706451636722038183600613688448527427692439849055331736429620897585725639114919623968596014242,69726994904505182084560795676709059288140689383263237286261637174857131387891714900631366716151149731,69726994904505182084560795676709059288140689383263237286261637174857131477029442801232864604414129316,8511596057678855234931737753504523838884287931207371643951793549476154403679891773341636701041829,8511596057678855234931737753504523838884287931207372268492441825127758785620453870350183262434470,4679299418175131251808026936800056227335756856714322891932551814975769247708567566149259160474341567090504871,1158017758700829282040282219849562400848178862157046260337283543037608907877262566679979620070698575312040,1200572908802207562040873623180362842132490126604504601500383335955920953429685624642216292442859110511785,1191613929833496345198643854058089065020003544615566003360783379552065785944964980860692782469772682048682,69726994904505182084560795676709059288140689383263237286261637174857131477033069135645571758260597931,1175935716638251715724741758094109955073152026134923456616483455845319242846703854243026640016871432238252,146827716497117354278739143733023838673170382336638092166723803748815948414990658263185829397637739693,143546840409942836392180390392347406625140628190298273512085147839201018916191594378350559632103158958,145734091134725848316552892619465027990493797621191485948510918445610971915390970301574072809126212783,145460684794127971826006329841075325319824651442329834394760681857917882902187287190155586074044380336,4679299418175131251808026936800056227335756856714322891941530914678860953242677899885588439383051785126130865,571203542257706451636722038183600613688443590512236868439288234349178307025604007404621039465042360251571,571203542257706451636722038183600613688448527427692439849055331736429620816465999207746214317732659311796,1039013190634625883170378143738345195176304679102462358880834173520037170282061960521608967349,9761701313196002059867290452443865620643869037490716699531540003319801661114811196209314931474161045814228150,1039013190634625883170378143738345195176304679102462358880834173520025080138187911511180162231,1191613929833496345198643854058089065020003544615566003362610256587839712452350080338166350935945826645176,1191613929833496345198643854058089065020003544615566003360783691784279959926618486312086833940117632169145,69726994904505182084560795676709059288140689383263237286261637174857131417598646409564382230986470586,69726994904505182084560795676709059288140689383263237286261637174857131457212727666696551027758445755,571203542257706451636722038183600613688448527427692439854171568727103758516094705631817811455479598134460,69726994904505182084560795676709059288140086732450793623490083431446599951994508846995186405951517885,69726994904505182084560795676709059288140086732450793623490083431446599902467235573640966016612807870,3712298222218200691641743544388139620917504706485868805842414599826723725530135380496714333492636590374105187529508631743,69726994904505182084560795676709059288140689383263237286261637174857131417610738619599888077929166016,69726994904505182084560795676709059288140689383263237286261637174857131477033069578691708491938247873,69726994904505182084560795676709059288140689383263237286261637174857131407704800453677616620386759874,571203542257706451636722038183600613688448527427692439849055331736429620329608928465972156154107297641667,1184894695606962932566971527216383732185638608123862054750601487502589915014138989354931213969152121353412,38332820833690675214811356666266060614334299287357393938118989531092662369472815457023475370735511162758480639173,69726994904505182084560795676709059288140086732450793623490083431446599951982416636959680559008822470,571203542257706451636722038183600613688448527427692439849055331736429620897486681970834894632377223591111,8511596057678855234931737753504523838884287931207372268492441825127758778365275404996741150389448,69726994904505182084560795676709059288140689383263237286261637174857131447322508488268629304682853577,8511596057678855234931737753504523838884287931207371643951793549476075171888681498700099245683914,143546840409942836392180390392347406625140628190298273512888132577309174027887833257335012044149208267,655096685835891907579353853021553845570064999670775408251792716304414692628720000125497701082478198417485711284483277,1191613929833496345198643854058089065020003544615566003360783691811502549280293563389156802534659089085646,314022468269594011359734633810051568552627484608611815276422247082406582282473389675525780344280637788707279949903055,38332820833690675214811356666266060614334299287357393737031054640833966923667313608065288987938318039569032918224,656327998529529235054737573024683333501473741522977453459563449630915212015891408700889634256196693409087483025667281,4679299418175131251808026936800056227335729893476244352626010814537494730710181134940193693524851976109667538,8511596057678855234931737753504523838884287931207371643951793549476124693118948924215039122060499,38332820833690675214811356666266060614334299287357394339878086375739135517931503850771706308998160514054461961428,1193853674575674149409201296338657509298125190112800652890201443906445082498859633137487759624764794189013,314022468269594011359734633810051568552629293860006148340368630683314057210715448169691819617492692412974505962616022,42724575324255069231799308646373404229713179346232198534928434744155902854942994086819490927778691156993365903491680870446295,1039013190634625883170378143738345195176304679102462358880834173520045632467579300152441156824,571203542257706451636722038183600613688448527427692439853440817908438307056933426375914967194993743213785,655096685835891907579353853021553845570065000002086196136420207994710792229374330544393681299893246582916089202717914,175401428183083481921464366653289968014589962925275,22478475410928516878506179419234387296616131591430410462045022368524302326753753828612916611314654502840116884550865630901468,69726994904505182084560795676709059288140086732450793623490083431446599882657775174884192303490118877,69726994904505182084560795676709059288140689383263237286261637174857131447321299710022967265184560350,17756431249283199685791788310678140297830157646768778612560013041120497180490232398642138522432735,655096685835891907579353853025036200991026672988774225452023116245827307110751546881601345878825949568159774834537696,141359589685159824467807888165229785259787458759405061075793306945840451029094080538546515448428606689,4679299418175131251808026936800056227335729893476244352626010814537462058950415291261712097016643994857354466,9780049302123922631960177019606282316170241557404062948518442441909309542223836915321568646684156727304238307,571203542257706451636722038183600613688446881923135118648129413757921201165569909809070875976014332277988,38332820833690675214811356666266060614334299287357396750432287309962922589517465011395828274797932346615667995877,1175935716638251715724741758094109955073152026134923456616483768077533416828357359694420691487216382358758,8511596057678855234931737753504523838884287931207372268492441825127758777156349585382111975683303,69726994904505182084560795676709059288140689383263237286261637174857131477023397729088670118294172904,1356792792903640124309664025031395164976485995186286792723337609847816033155784724915517764841,16054316580033724449046491427759987682061925426914286735133149866675280585071521390018305012020622,38332820833690675214888773484147537984962492855034125674490942388004894903573864256841882650763907502860432160174,2218308390974274570518190781446513988644069771851562936176051259258577151409725877880638240537438733603432440030031618081204492940719,493794722969402008304086634477316918908347143543096442733064274025520380676788007408507125243135148374182713794606539,571203542257706451636722038183600613688443590512236874425232584187207958070672945317291774482567695283660,199442161041416233245604062451847047458174288792897656073983628740771761256875492063491540,13384336861194500364273332201255910838811749197774908311615891979449299110200235003256728279168501,4045167602479463647540090587758440432077913974943125851511831668767764897796456434456206624894470690109751033172831876607]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 22992399226612400611658367915014874022255901272719650291760807037080619756404316528141877842884504617331890148999503190224417492087597318131707244748917931339986644163863163094323069375891583796600659537217496001166538766215673075630363987934763837626060945270264468239950102742417704865901219263611469110320411550087054227981491433425134790762504764251926811603914436242235168177275658834939224431351127001955098898772155342499846227983268232638988337350959230076068243078177880644649905869580772797598846791460796869650771600308079671087643461803612861542626156660980026734886888758760754765275384357977836621965976873903261602894028892900286173768949721659664678947103574377908390325037148958179948583995941154208142221428905366461870837118741822191299231271336889239035886360620485314173674185748758192821050390011584294432444063393066466257712984252778625911839322790378846357241128950963863846448468158574361386700364134405111971130376057428725001816857781245573841973520345939032876099331293208160455040090822583912009430969823200773780823479052584167616278664378693597573592976597482256266258947432200008042720045544843752576863210061462671885878521649816457405518166738884727772270503645747523936194107924272177579889276976125109850187179780829157762380373481114782817864161668775226666714062789968644678910049670105905304886014248777298471207025276888879936035893185422262216118080066303067529708630259932878889442757414410382124655589834066912248658880956428126880924897051002092196141967807568717240022255592350081786497320816837422172432527635195749732741882345643118619319988264796491541489705377904973977353204576635325923188251449200285688980895146803235975584591762973364492721131074574889074414977953350802840017096985377538686598266908713637394081802545150195783620077087340420823836685640391090701776054097884657922164062477931631510579985233637544925252855410824321639650992146838847642605352959615812283094720687044100898745963743296799520544224431946292101218489708459350985667043538602717524140406429982244252111378662024766297987953305580304451918625251403946762227270500184278725589842335372715723539747054548660141385412935049256661414513132671650419020598622004678216894510519125033802324930467543430743635665783482633649837878108071984441206958411672632328160640458750247925598461547234243668989162884720382669164346084807931710550129346877448758588357012403869004806632870860695128571988356269525676766104612403405721113889073059760593406208607756551386859363206189079385090285539491483264067040846659193203373333838925102022097638413168698400604398273705226124189642071670296054568046088630316977919714804799061496357807880691209589392004203175731729494701159453150069324884489049186087965815599985681988860459192250216513592667608845245637637579777584176557072584908026410758946330570319234153848946293674755727749459828885626324401626663323972160295080566770112418836973457785447285207508175088870592102999103380524842835085809328883009314176858463928440004981808976952842715286069553410239893683590111473709117875884377210333193925259052567038444124657219204127158223641068655687493461446151149251745133200324281459434411183880)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [199442100303360624028585545281932424424267665212252623045129707317015739052392397098038852,646494481713805832071767506498023683255314451817235959833278054068739662270992690358156226019155286912554224949769821,8511596057678855234931737753504523838884287931207372268519679036395105017112512991683163614983907,8511596057678855234931737753504523838884287931207372268492443819375469983334650689142920105277156,8511596057678855234931737753504523838884287931207372268492441825127758765066501003333677497824997,949763333854685704017085370634552574932451552795991145420388761918711571506713738320250506784486883866532,571203542257706451636722038183600613688443590512236874425232584187201975976784444291993459850209333983141,1633830183251281782748209497205519570311295222915557981960179981802879067829146491863766775734,8511596057678855234931737753504523838884287931207372268492443154761472090876714237239389965105079,109644454175806151564406605872024464193316525467895211695819273485863513042064449588288917547828492239,1633829685685130232042173150908870427539843579041981403950452553041251551334537593498609235953,82048843347964053435480599249725911681838110678696010622142987624868478890192428715343696940794869870752199265483830245878459801415899954005858364536831]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 14602412840732513805308186621109786322877117049770808639805279375106870941056179650502091704263935239871386376838770136015126955994502904531528437955010685369972897923313673702904164311095705401678711803782460873851398910634655809381661742066895170614562773074252066798947363807093916632237801886509230951909312579396371779954789211025678248994435524842174240346941348038881002680862352129053820388052163422679833280854054140267094839512041408926420856445970759078391228528268129808916332575866392659010723040956358969991492063298302867634170015441723063918578544538482943453813378937362667476189902290221838949554455076036641026197494436646095891390856395202481942272802218423282150164351651964128248072476226827942889322281435557544998535410446580055989945187337690603201438638702532212229798075447201505086166967145601956917045375397759175628859089789466059322632073417730579705790877652807788498898359671856086539596503856324199808590375070394046211605005218548433545231045249159532193897781897543741862554441539051372212468617422278150180661031438595584765554735539181099123726588685109378238582119021662535826690287772911869300241026465358684514886329320468128592608775032145688095758205859743950166940684439016497749151091287587452919584213390836013530730770419057276745358240829066976562058149494859777066181880607262839202581155235500449888931119307920739624355992176168383958050044932388414200732216008579931215425508350858530278290819990657042311760740506193944483533563305739699210961590003929152889159173420732446956105923742788386592819086944995597374856215992652984468543396993038552325808476506598054444876186793767143175627672845869656323166334366863192589357230502732912138859228642396828003140697383626441030273859910305826515291713298962339433260923990579151271513973793228089956631211742486398752102308236332757208356360654108954705288576768948463147540424181159970833557976341455074262080318977056066553865038849612532300844433313285281140336062345970261709567562034888605091187655412329250500261934614379707528690726740945280274284624502865816134908455418277350003257537051787569663020034362284052603383444383544593545883273301930919658961140029915686991759581927799027041141911839161907847612783253514867701466247736496555958094136690074517686959793189626737518354744947587776628127626750959017128298210480283681353603027548211366622135281463407732198446978333198830859308897936798468913753890912280359719066096233861073261718462299920464513429998319017991319891552638024320671595753292031647110955683034873734240543657376379612442777821315769917682965864837011951780945193592224968771031399165487576532400557598688830910009592940634575615515060536482686691689559524044019309318214425846219483618854169964834502466020208204004432419709552098788309325142245239320740868)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [24345959509687576175364444235787847561828578959775777501014660462141214160972811450438,69726994904505182084560795676709059288140086732450793623490083431446599882661403870894496247401527367,571203542257706451636722038183600613688443590512236874425232584187201975895654805877386904277200664639560,571203542257706451636722038183600613688443590512236874426695067084554838069084820417220392015107807361097,38332820833690675214811356666266060614334299287357395545057078690336909188035492154758357522054551340863140771918,69726994904505182084642323261396663251897243253725682277455428026719972527641382569685548717503002703,106067228877151385419309278831504256482633162117932760737069149,204710522983212065327464256134214498411,29858083932584272730073123408623898,135784726042907933832696599416780979693641331536422661455932709463536410789100396405176689,9112358713290766696099436941775472890677403474424188049036993907616173645011216464492963964238325,9112358713290766696099436941775472887865212791262037245144050088794923104176754409741359880714751]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 38939572241492955138047427996440750523736627196713186543844937120895891663934976229003883872320965625077698428753750121394642631828058102430095821901939053477636867787400054067028091455127024296061135698332090141982573990423805271669825360265403968186712859493285458957105329201109779135802559518616346176096067263874562530060837484292714856789543572842215443092724300984147671749832688183490624113027198855487234034518196476072697898396825521577570370572524326182877988632952974181636177611881620408026251161277589082804332851323908695827863669029199039822139109218600367328776365998358724515226792738426541711747692213094006960092966247963569686534067472453879506133771345870479254949937566001098582055638052771380641347298327544698023585784051255466291810511531789836675598520213432012094536300878107283803841214422720307517043151078931497860361012181731545003954392816500973067253450034510180268133393728771213580695710950427992493173124444783413197155442899306148401943339144113989696476022892315081634116381171669588151949605620377664645704105415861607278996903453586182454426300712635057129405035890120582077846951960539895658510308285337773153225450075654956994454146035821171551591119686258126400472884244764257194400337078343502829820937534653154020745753464544257527650681726517174724129010585206644305392008172243351320936241496612995482029675186393660939056645767860736658063617363238193144927793371981160448589548764095771564023922946562963492658007649406650882460089134687801417123882343047462367136003326096634613468747268722160014473502246044602002681007286239843724966382721256358539564024486083735258479185811520631538331377374164693805249697567355346495389171382079535236263053557474970907423356309486659373887707465994564177147900174188779833797138742202162557322224427224995698636598471124740219144272921057906967294081725552357306191968093537505302305501156703878316054612979528670418600447458342628285472339123060347943163174845135538523107949828337048500533229988382547083783438962549140292848332662970833269508759692583817829200456652316471053384394749471680600979626779356110447657862829635526158306814283787123603306773123382878850824003145866744196414410017937934371758215724551749486939265808230522635293988129222045598256755839107799508242963065911901694108379209923419721231168556027336259047126101720978926197501807501619306225836318769140519057768670575319963687298098756764218359097556881310383354872233129568847913294237872923270838138596058496088833247455509645323115859101555094130081801751460352868895823072597223643582663785153695929383557628755170188653450621420794605064251191886037047329231786078556907951628562358515941863726708016583358332058625155535344110869728648811772980083847736656703514700956204411903018688620080084488291265229191068381020612926636660246576293857542246877805201582850555118416)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [69726994904505182084560795676709059288140086732450789969735990104188574127466962968466655031054154332,1039013190634625883171593080299359646507961755886490850892558395752366427907755547910461307499,69726994904505182084560795676709059288140086732450793623490083431446599902474489423940746151637138200,69726994904505182084560795676709059288140689383263237286261637174857131407695126095281340031793478425,34401264547527393225527532159023898,69726994904508166145714749845880983240260565741704827887629174343891749713943003419019872654839626524,25312290480581037828008196557739621921562612951298845356407583,571203542257706451638179106565298230477448006376439384874484785564306348102729343709762587271555969039136,4679299418175131251819963240982911343716227180426329741518967225818618893859754031266195050585090380859030355,571203542257706451638179106567108034186731763939856224644322621499307737945667923783480005669421894974336,571203542257706451638179106565296794887234763235562389002260820290608972304415837208113830249063044463559,21156363473348019680602355912835223906303192537562651171803532103777850628877228276711323262005234248601686512225837826292691,571203542257706451636722038183600613863693117277843562132517528541303324189486570566267601313445454134228,571203542257706451638300523373776767842990976417397496003216841456278592156763276028130694926711799266261,69726994904505182084753481856819025283306651094148024557544966265051242011316045947937184908415450070,571203542257706451638300523373776767842990976417446547833145962914502765186218235533796991600021066595287,571203542257706451636722038183600613863693117277843562132517528541303324189486564520310265609398454959064,571203542257706451636722038183600613863693117277843562132517528541303324189486570566267601317844574387161,571203542257706451636722038183600613863693117277843562132517528552195684948077208394002430042426518387674,571203542257706451638300523372872142267152431567668599933141130428015927971246400240128998543695517170651,69726994904505182084753481856819146611294578062854431243793267260238744532872464733455014344383380444,69726994904505182084746071163328868177778101862300356205373457902489369737784445741861436936012544989,571203542257706451638239955779503201600148553514967154269144101043865520580443307129053182450913475935198,571203542257706451638239955779503201600163364060368413526341131736418311732574724072206167776786427001823,69726994904505182084560795676709059309532851230205512955629575676246695206084019469583869143203036128,8511596057678855234931737753504523841495709378687196405792737479512080972244757097724166275185633,8511596057678855234931737753504523841495709378687196405716500937041832909690002248201771535154146,573444380992422383084789925442475336147196224583619508574586613707169657947171127644134178510509176896483,8511596057678855234931737753504523841495709378687196405716500937041832909690002338293557976218596,571203542257706451636722038183600613863693117277843562132517483939812927128240287494831182130705342774245,4337686864567373890336776880753560814123708312537719344057759330476104308684916183210506678806272546410727561392103209958,571203542257706451638300708646547301853230838718471152076456315620717095282551081718171247830135690345447,308711156829611785029353478600212825625807467323679680726001944630302242647313379325072009751085533844401051371550979272889973736,8511596057678855234955259015724993481819659817257357822545956550199246661818283058729564070067177,2572472060064514141058946120171942450372370644849006366963329194505424719168070556483456364334818022015675700071448558570,571203542257706451636722038183600613863693117277843562132517528541303324189486570566267601313445185698795,69726994904505182084753481857150484355833859425966807454470221289536099911559532294186684727836130284,571203542257706451638300523373776767842990976417520095647217131003445460500050585971373641899301801147373,571203542257706451636722038183600613863693117277843562132517528541303324189486564521343355339519348030446,7780118508980580294206898219389390719324918647409263395184301546657759383677160436229931623171013219073506287,69726994904505182084560795676709059309532851230205512955629575676246695206084018731551954616124029936,571203542257706451638300664182385034723811796067212923706076466233488866082307177581197110068243148684273,571203542257706451638239814970894934840655721792169505754987318801698842554901683321071951599576297880562,571203542257706451636722038183600613688443590512236901363630763470399247151552934838783660361999433448435,4679299418175131251820460564234158801816438460057069259655357751878641335826257435483512138250502526193482740,69726994904505182084753481857150484355833859425939868325272499588747188477437697212120543763084983285,69726994904505182084746071163328868169550177145023832016195952629311112446980560359746484281559596022,172635677622682855459434132047025894920111550909676039667594766880105165225379448658715654127071125519471260908760618025166683127,63885037550866438929845693191285990424458337789706590889485143334726448369833704472994933668302399232955673328632,2572472060064569189516977007166351719879455137458144570020006914113198702717980385602217444301725950570088514256908696569,69726994904505182084738660469396581407130337520325599740206306854173792914632632033528140966458932218,763336833825022310165025363596234557930603526792985599]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 127117419814309806387257653276554625186975111701252557308083657547894938490681092592688368945608805242634262448512091588213442362755773645955215806991234480076130551360380857549561431634310217998544718869191888529324893392199875982201075844107847900636009097724670236510723060321617143520407134599728497002027813325395034567745777010193815230861010969316172873025547664005338749138784171251808425028036550461267719792100879387433089808245521231965417703449950527166472040853148435069949896911828549940287327066484782936918349340057658982377262576936484888816036742509018978315865132552563058263617728858914743504952436199478479429230384562181689233263580263994116332552399251295997747296031141111537648239930160947600726227408351014766625214015506254884708640420026665698530835744204172034506154717189034520993131030405160407688407844402423290532495881641999491377849753809611278256842273593325884998732396357453934800903577107037327342810378158545106813729618048376819175736152496406391924484177249007155951123434180594144081986340515641082250543301670786397567965931842344403363216197225954191060993078625502445587627915775353148415877168767700763582502582126860888071418802774749904617498885337578909293316402989327163852279924110488833571941854671593371327390711574001284459564414199936544853939749313313646918292092378583682808959705408628079629718294373214845977505407529459394692797188470626899152863931637435538803647682815710299796002612683001775981807530671226768713905026328228424262525272482586694285175319803960225127409387410391093272657251230077434951117677455878102430013205362214615122475086828308512226465960179642450065402000549757047575328529394840252515563444239920193457467459144978890299442460516479184577217969814605413777635579426241492590565191612103183027533738776977044044964199799387923774167713732971431848873688507706234500860867154350138813376564954206023062124230069867299908661735933696789079286033036546953971923466461333908667007361747476720248955172319861016736047686294269694962908682262118488574886420320842693867040902374743481330134594514940320985914573105836181550175409059677682655667335958641732802578862065284447717830511361506124500181646826395138076634418491480687101507590431073371614649184682477819105670501346614432635839173356198984181617587777106969380147326690329376789420710782229777120294648807962948049639414316375308322170820734455188584720232591772328622178592141969747552350410673279545648705636378972072709007839659765808616783646666873207302444045231156026996219537742226846470096977875230546366620780950106324551712848918976265166110781757380495140387801479579133936356643131846098641854704866781894150347471368090420816902811849583826594127655133655179029919674654868712960668239784260058657279608008992151926852457623765224961573648714392561608673145340444750755523660971513245188807421028062530706153824301803158688148189478583802992414710062237291467727426569028266337242167267295261)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [522131899656435757058011786191395758042981938939169884880013384265648350139164192699433497934514082890560921061670068,249128116522283008540091704243221625033170843951140857376237049953011665321770233565051951228318475208417190072620006076831612134,126832664872390854879520084922472199481727034290680603117300610127447348925720076138691835,408834147108426412502609958326004212833981829785868624932734051803580159636704451851924921915889058392736521103981821,3349169333112229171221380778684045318528291769407097752679992949193044834430231799858091258322544614943008149937252842751,21073691116048499843554886616448552546985015415664305594009775057786988674262334462486974794880316795157517859914388502330629,21073691116048499843554886616448552546984893984035344039270821943904063008948057892820415551144528372194500899170731432197385,38332820833690675214811356666266060614334299287357393938118989531092171753077783007096805168786700460573539286282,37684467386427219852216000805690042190650325601035117276123284256628691729403255976292088405982331990908660419351998537776395,8511596057678855234931737753504523838884287931207372268492441825127758774738497946152853626273037,69726994904505182084560795676709059288140689383263237286261637174857131387888085466715255633407491342,1039013190634625883170378143738345195176304679102462435118706439790218758437017728510094064911,8511596057678855234931737753504523841495709378687196405792737479512080996425192203621788589079824,12282964469735867599654545188618663004161046085262018954100493241252117925310490546087024367090961,63885037550866438929845693191285990422648644589244225391382185805384907428827117095437498212355501916718110981397,30506011845625926032568558944959768,62722208737238317710617,116206206350155187337524112553377139558228621725589578078424682472926256077607362499345250321218780445,951961242420471294668997722746062273723329095869103597516738532541246251410656422569757953437474744286496,7798466497908500845928429344735742146341511953360701056198591593557926489652100407766857690521503845849349410,8511596057678855234931737753585406974314400017306808885446754130114683409208954405603328892452131,646496285394509402375686525619122017466151476341433521422938757250242847535491739325590610070371816489367601321983270,8511596057678855234931737753504523838884287931207372268492441825127758785618830232608125604707624,244597423605445760032072782713695026489,244597423575730362205173402111122521404,30830530399284352993549892046994794,17264260927333237494282511222760009860424606628408024618795606089923405144170633123088955576202131009614153134086913726622057581846314377,126832664872390854879439205082470747562343033245419544225279688784613750809493292506529209,571203542257706451638300523372872142132344470307198127428772230741333772826916411644991645440872860990907,8511596057678855234948022010147638182139928916446501880902403158709803972597910758865924591304125,1039013190634625883173249634222322717226860080240843885786871497309295704925444845861536382414,571203542257706451638239814969990088112358210456185224332894576085879914728282014330248087943911395409359,8511596057678855234931737753504523838884287931207371733274557060392704335424561816611997089906129,741425236655757698876597955663831765117552799671401446845885570258343619837752630839136406322179651780050,4679299418175131251808027058350260813275713321424030704973969919621910124500578054382211781665049747271040467,1039013190634625883171592972448054446004154134923345718536134247668909586686030564452580048340,21156363473348019680602353725150598239111296784055200042222710086625477035856678218754048112492988237004807652838278340656639]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 98255332747776343103072802920453389869580895937403846828926969757616048950653831381662442310075852430372575239487798495491993150553365749342081303629332006551401070844184963645535249162985772524812084963085418607000119943884553873416080928161890297092338716193611579162338517681458359892701160287169866503862119128032708795147304165485978395190820394210536870118365946594458081222149660911914929686989268677811482828800727566236603786935299754409022031172925005140606546936707540875146668948760151200654274353389936121962021802136762191283928114100250892944552235740628361263835849298628628742145366916461508052965280038125627932802701350254587057496454119417907846328399452439459416957902986354935701266927231321196798591926515702100824298584998001923080261425660658736688997497182212462821206315437025103073596890506475637306251038293039342507619563862384797740725250699575937640457291982330484786226980264038445386124612530528561255641721432862660194494103992414573178094894130282221890116625314314624114907045283540407439837088911682178034069190788085491492942221402372148280668436872454678783725158133871205543875592723592245668814696693024659361209097047708565398527436981505017429136307116112033303814932202078082326060159933087556543506839297812675475745288852054591854283393473387637582260934798557983775962806893605344282199071863929741348274599603273846021163597921908897003081403355288966875714724622132160766972630150833470438175923098992874547268130453406787292240539701481140265559177111242625137017298915976294053201801960916903045653436959361766011734019819805238435241496572363906949289617041971617302109844409964696857529213264924403189805840507629471485275794133678428180154223984262637310560407410831556047479600237134130619423953425172046701675681602530883592495283213880096748943444947820943034049574716557953360987288991365729062629536491716764803992990054397250433762923261272600443817595852773146122254185190948481644781026363659664473324632056781910048085801445100523884930281938729427666719392854770095342335841176908729194679872685130217462891448531417007431304884539189836321493360772012402979758559824049426090751428737582461731870932019153170301359479466154938336237810485586181884689607942093021808042478135223038824359363594898044404989879642242388121081053609991410544667426124599272159597782556524078041417040565007339470090989556852762595180270931979658434417155491502115402471045696170098149144468643336554987724488178938660662329753738841500468016775490002415410461273770294275653969455792776869728880863695465284820751431583628261235991324635245180721774435794940735198657046289383635046355714705971133924442857788386177940842241736132965787686529412205399814751768253749159266793228278749560283851890418430892988704886852999668588826021888807657159058812281813740915217476221873670422220179813138959949774159969631587568760013266993137491143423677583531867090286047487088525285360974518838608936791610899083565976)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3723874771756197647669024046630,15482503036180524277275293589168792427043827300466252957187462009840185425556949548626,126832664872390854879344845269135720323061698692614975517921958779133678214188712459353728,69726994904505182084701616952938380405688209616302097808321220612632499983097427360895743397023825541,5348168174493918680726479748742,303082807343622610384487195272924118666,571203542257706451636722038183600613863693117277843562132517528541303324189486566939490268583541635923597,571203542257706451636722038183600613863693117277843562137633631700279028566878845838068952524377565544090,1039013190634625883173028535684892258154307864909255500746232897896569930121192365551421341339,16020945858659373747229687119997671356944639676754439036428450431110734985582693573993747609403037,2572472060064514141058946120171942449583131764607459178956268757961793808363905850515691899874921735622797943903195610783,37484418632985982056254483483541152,172635677622669310718860393605380076741507050305725218259088914916173540091237306474629634839468310723049591438120322800640179933,3349169333112229171221379910825219060150888143589540139056770371257526819319574003781679704747108922355450831914414489354,4475533819449107346142040647921916457082778887560129930785580531171085,1039013190634625883173359819509538205216146639557932019487922440400311075266848404002083815184,37684467386427219852216000805690038116578372865358559265430182604368284870327480326554252288369497956414806279577323532566293,126832664872390854879196562271457277161778945799698002434515944519337235928619967523700502,18198567897909554667461955663723752406255419166,2528899519987471951220453634655606503883774012194876010397576603209074473302662880413104488961948607785798114311718447801738736025376,36541956938209240966414832804239251042351003582242,154208865999145605657357600560555245348,1861977715034592678227588477157617235702376861898757765218675817850524565401772334561891729194,573444380992422383084789866146973770013158582661274087850712339573726754237902243776778992998505018146604,844453494795936692562240300570886815513501998740797588697975370281873384416376096401696292910272098713389,2548196546845604386103427750909246094065454,5215402261261605130834876543746753446009909588163110172720756194354968610222533457863706333850616811032746828929966391087,3386917733286450442195134919958668025693271979477238247898902172494688653179010865,26936277996459205673998927826140978,15578613991257154754108946268569395,69726994904505182084560795676709059309532851230205512955629581120764565941099434883577588050689113909,169494825691395308244139977623165419319,2572472060064514141058946120171942449583139175301170367204299822557708756670180951408109552858358549252627273601836498744,206045106109536523764708138832599301946,1436883387809873280631166011534083413401316458238459709,1158584938632920117683505823226675206361893904924950096263492377061228827425832307678708793701072023961057195136477524640393463582001307871985476,2868517368893374050900103001906000939166341948370768732105519384440130092405345812712184371980068999116625390943777426545110436267283389858272701303761065068086085543903059,13630809339459857418953168171155286,1039013190634625883171813828329506239144745845565591377364717464142582870981256500959038783320,522114914923060541058198039274573794940497765441282869787328065822158155674500834826935007642244279262630522747207518,2572472060064569189516977007166351719879455139268169027347073700799814750423039727977523033144908609860399845625173229407,126832664872390854879749244469142979919981703918920269978026525855038943791809456825810784,21073691116048499843554886616448552553450460322603060158231025542566664616230143113819346724992902127516936190049156530814819,19473014846539531292476234301489000,1039013190634625883170378143738345195176304679102462435118706520919857172748479461525708455785,1548312472999502171618553131944509570930658267272241759953821899408027847695674013511137214316,8511596057678855234931738637170720435470669013824741618908587892131347717467486922832732458434414,8511596057678855234953449764330637378800090029336621062036902027140161501988347797564788450639792,7798466497908500845928429344550466661157387656530238886364013910804186752107621779478042303850176971599364017,69726994904505182084560795678144649524424308953225603419939203193293083090406151815712683771581022148,11585384211127971300445436087883760999792420446267044130988072962781792914309947695769260600460462909325539711235918108822908209887035347,427425235076546225523470145636846777110048426236578762534069778482539583075767829573025698570870706605028276530038157441257980612199846765300819880094842879]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 5465245740895328732338878246086431902070570490332987881552182471000399880550814203068029296969142692435059536435977661251101907879581928700598012027055056640461920736783127018960072791921175977600284858008670451007803063880419963511395473421273265504023698712474385525289568810577926951880207736604175799247021348008183925819004254302076742996079982486532213715506583565372779588682138049643993589456217846201446312983105115218171671863817685233476601891365953410734281384413722585780425430472950757831089515226467241259438270571391383643937136141543816197181120457135006283849995659705670203015153890409174952260205736095048198955031187638791158615707445410583904364141161099866998525665761903733452641041378032676093652666671278153304447758816980382261205042696544491376006646918066771783585780839619422408339498183291603649499763419446650723932751154852021211327413105418802236614879467973557018680386096808428169976433112719144081390128907904063090004522927943645763165691447286942336023605286997748770057603880116102625020342449526487781001597720494709688500955507046797149638595604671722692195203700505432332351941830965113725215011243990682411988916988190417416556141438081217201880220215459027350634785328968989960540854933211291099216480611901250788980090724389138093012981540819705460120648909712616980815390152156818190922750050645048618856628075165985310037299613382504909133029080497066553567349299150671149708068730599473818296591653431318311235559234699542971613536884782801753609050305665457759906265079327420068294004798961852819999663792611436958187874867129963145468361003135960689097335645528879908315301322887078013538898834860978352030010764577507535622855397545635515473323211697007122509030913331875628556795585475484834248507239545799982333134459288489999818485123831089684731701910290931962489215302063397303227690506245461532458739213337780863877948187029181749561133345881626901814090200687869839776791631282985841265381787046118504855803066114575987308870765048722812389903162994785959728156282206579191827414101585284686287222661214137270619325929674950597511512173468498422326520177669419271063856982124189289169714269918260602618676428308542034628855045230876626305654076078535692849454913002169501681517274538681399126492692962941633315248173659685499548080653703818943297078323695907390735255807218579500903120624065644785309423589297011750839208300144926771009784983124772947174889857348637666373741794715612314683990840674586137274222024414315425301262478659322802078756889469566943269931684058343645831570975625094654113614382273534856592256200006882240398824747663009200665477375084567570812424166981784212267872936639214218799597952494862025285695752262617367204971641544339645417775107170554074188867047773846498676345285354597163413565219507604383424811837597250622796242090149004382121974314712400550313127414249661372745233545050245662789649740981445957445593983738733439895475387202807707838182499765474807419088400487163120065037463276445326448031726306491405900798633178611796)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [21807690628388194188430933938704446773362609171360745517724253967810556281092221301511445690616880575281538408872581741990818549275410543,1039013190634625883173028535684892258154307864909255500736926516984882995848186987005809377442,257257534970838390205539930205941347188124158612521067129207148291428944863763209503131725538565228383071738592633566396961374394,126832664872390854879196550752121906891209348097218572590391147308965311385584906260300160,1039013190634625883173028535684892258154307864909255500745568283859057343347031168285107405207,38332820833692042313439130492213989428566291283028509265316217591101852098355509277049920948130866902098006622631,410065459802063739977993572398785747219725371413879199670116807438888369879814331742404886229140596092089410470920619,1039013190634625883173028535684892258154349771276542722266204787159737328817340435700746666432,571203542257706451636722038195360968904082293440266822010100422120031625231973705115333753970090508927480,203420686194638917717968312656258606705363101248347671122127312354856019655189976382358013,1140431654594551597474494815242694705248351031260201471]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 153035491009816324706751538525498798012223222476668317954614976867118241038891036359497761387276591812237030716075050590535654219014340468877732841756118575632752510141653859721978572640566377384236948530929386372117016469372866372627374934015340383206287747584450574880762976713091038653485059002543611576213736116987830252937895828712476187161434943817383789562653770090002387451638519292349976132947420847494939898998211772213444598125394248304673231312332207759858065666729948758682296679462390638635995741005668690053271829805248564773353661578550769260284316732894811699265251230026209560032881848652945526109874248070449223673976859438598579317132663552617658248951349741627642414070598248062254634601739626032802669721249354908566207613327706932816396441825042558573111871097233604191530667687045293409243499836978162500727040869073865092726079503331608475187527475980817508742154806306428314880322095438530266655509363966718024550566909344729199694053694112728138622635013989469957105058520514816034167124241982298346023740912932156982775315481961820888767686559564532481017431985349012809335303151765015745046595360171701836253492542129334093879555611923582596867164541047849837869833440065885482837851700767240885295475304708634617463181623326076296140653576846900775505985092616899058104537609030766274520084196956118460055784421313439381076245397409378974301618533299108313263498000768413858698091691992470361215915496893960039455320321903067613062539073211749524192698455544473702514618490713663984398900262865020293163493188870916173774574903149438693205085815698907404628578160787587880952335525649593062825979640883462421767060056110183544149394476598674527855420127028808040382131178937112570386408171697618290727981983000803343381094682891055554976266370906382007820462434594464476899114317722742273118391492943828741654669144675008028695475252490047244444597035419914766244049859524697403007004064872557180315585379602001511366631131839994542516068969082028498815698200769527189854324762946319675943718117055641256967582992601870892821649331527209912338999864352179748303196520489104497887301497529963010239773513877144269293350255440397033688976780913503571534872748448599428055094693116204060057944578865524541760932338169575984039738897429971651554408691723532640104832152310812562624273792907599648349579914634608138582821502413713327253864921830966146674197583712707217628108268709301929441694593979130252350643144652473557178173082857127327507767326405422187666377877996062542505069249640466667180399405944275631767109363499849386036588625800039567635820933268121120467410222382833671476567272686373585353862708553381822250905862599545110635422053826624116268718748788825595382553088315230507186288413515183998138099282693657395936005269216061976)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [126832664872390854879520084922472199481727034290680603117300600217879454065552937543909973,1496454774608204464511978438566686694120560096914635101026192076161622,43812490794690387782687168869614178,126832664872390854879196550749309716208045004773249808309837451995408292654587515905360533,31403507686869920679387198511467449607925312330630013077295812570923980021263698511894806605877701886857640594728891615134447,419648862325629238891734851536705828410866346518154706192314155763,1039013190634625883170378143759737156695447812445798385462060507247491478507083203972809474924,24831626732744008510494176782325571080432410972135473100090940949141951550544166699890,281815159173340778083340817576901428086,12282964469735867599654545188618663004160727308229855889554370079151273553261578010535517298475968,951961242420471294668997722746062273682882592042343053209205330049279222114372847155006192390723994764225,571203542257726822993742569193167071449224527905434735711533012105088501293790637789419840348165280744388,100622044936076227376370051374046427610960710521172467611694852126115474529784431329819004548673553370,136959630461092195447831369544389544467038749343200328710896015891057191529495500212198838219789429825727344841317885449714252752500216153052,7780371601230438903838571700407069911222348324078737830745692789654511862431042641350569614603855403654693886,10147649648772589463951851918062827937047439784970849897855456848889416652109488144435134267065586398220698623]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 10609296382111877501572090038872091867888847881199626095140604165190876086496627209949606601724183293825052963503876685538431501005743815659227255109641234312445670508726815539107475391405025695027407442996826436610216460345523343893706238481673753382076561649918104167087884865430052195231341408135058410372410437560629216425064644840107773521125210782250522461820758679735886029929855798707124547393897987749838474294358891259635946491313208334571503678619899625084255298375204931027611972868601789307567209083735181624099312080909758336903848002096422334611761039662460107444192979191606186522119580620529451948663378350284827875131798054822029744094536854066760508609750672158777671394841717990691683813493677576103576930919660529097068128561595184925876124129317409588967945062877258941827475697567629873707883154645107460980201015739669470221658183958951116423603627473573905148767078741748595052366818649191250083798639836258160322966923842177149976410045209822031316382239458312398494481593214468123683916573927319978290689719059106071725529362360961034039575267965886605469577022644261139796212756171719607964256785835787412112403628653445802729472113668429122891903029608766973331591739336787641439919077219452200409881145205834733977962163653480043785629908156110185990358802397654420039370927846124161624544658464615416786770607130979728805589536134430045332816765953523340569094867661341127101534557927572857512785805281836239649755624391156273149465599521677234112059884469286315153684168176907685258276711346790566563404011486154026978379496224233146077547308919676558284369921090707781730443597644522817160900967986217070460740995783917744330250247288362864086635211591586756430259896454436122413809666253321136736370889785453600748400200982400670827376790306457588596812107805105433535568058585569294516250384019120796891042669524459660034134868923454696902227422772071605158746847718961678080209964680851897055136161843962782200479910474948801972568826178988877932672906212036197064570303616310617732493109776589324630256406938507775772193138509877342270964358903794187823323139777710184960948081982205801926472975505066649704349916258581919384368332641022010473210174442444857430162966731752830575322558557808859701223567146696186960401289592671792343041749720723321322763017767643767564391488717794942448638238639039719149858617145072580328690678809935425695729881511372220258563322949546657009508359383879851659885125591066003324630870146212708718607202278476754068374991640967430150368916964211775341805833854550372945120035762278411877273820294836763086707951123938892758169642490111722067452092083044009982874762266949993869362001009773835622735165921253990235402915852495340914511150018325620437776195605887409884413876235861730055904262651072879917373969304160344366234654125942005748)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [8511596057679158791806439100048102023353473721183012520496123148990310590504988855236793058739252,126832664872390854879196550749309716208045004773249799668070577806552650633096788535526454,1039013190634625883170378143738345195176304679102462435126018816359804087576150398977737606296,18824324462786328761422470980060313,29858083936209868984800147666289819,227292201542308676541453671528029447717575300524750703761477421028764331937618344256226461,951961242420471294668997722723445637348310630902788900775236112999612623499684846993343974206955501765790,5651751793341793911060699408114416962198443682424963992482204848623369465927023195962753271004320675334833311,1077386947982428330460214490457895153298141241906438671674658338860020332977211167966906428153259691721888,8825953877872052883130077105831077095818373068508090999633026278079917447230405875442519300017938370314486945,763342315214398526836751284274331144144846897712383139,79967857157701648874432843386845239378787435667574978692873915557351966200042913437695467118818874285191399064740,536917572223953323434171031388524824362172604817843441162565262914646674657201115810598145938915571915504350671258789,2221504870350287434992914509573567252546726,63736804157279755500245579369066864995481193718152158412831685336484180919704989928440495325341543717349575738538,63734730825568913703393315341134496452697481106007507340315677414338814320580306988998276370410053997455244117163,50469007094002521666776005806908668989466389648062538876903000030659921068,239227959216143555179931095653745728580752145793118215303873154989625374938697825667007661,1580432800146198529830725433074623290863464470886565038,571203542257726822993742576603860782543101221277216025918919588215437837825291149257403681418598216549551,5651751793341793911060699408062525822736424576901156925799761997072609441434882217887801224945969927467156710,15482503036180524277245672698890346216802368746734595740946954589283112709062551258352,38332820833690675214888773484147537997628025745792363344727457746316038489519709969468476129756932780876584043770,453161404079370201616423772508318614080165372699403646678723938055372151645282077237488646166106799156700161838793997,100622044936076228104885729057133964665125935698724857284207991365511954762322341844965205991009404205,1039013190634625883170378143759737156695489718813085606991338777422360318586072030416866493847,38332820833690675214888768510368768622906089696648103029332037706061791424542396082664263559830127105728755910126,2572472060064514141064141141089820283362072058224158802053431729259014648519409523485672106655912190767796706613915665919]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 474200029940743277872201145290250335214574430903398271123651081909127459684977636290684983994220071878098764341815308746229098466547127357381405849431946540962533605936381967396142944511941325042513599425829701395257775106431791846585365904498759992957453187163401921976068084526753024184259380257735773534699189996825286233583041256206448651959111229352244275970450198968750664899777619682073244208491647532901856687488146408699471814115167312361357868905878413844252100208123662029014002944009683014250691059323517639416271360980028409517456762671671021601715548924089096830099973150443803965974227643586177365761169973056378181721680801783949053880071119174754269024886329559256822872532622619401365444445332552195138480453870128949445939901463765668291175384917334481512379241107824207778656619880826420449757334579556454274868441412485636255449977724413746450314726531092800811424984456505873887000735874369650288317006644010487529242062069978883458105237400504365827927451866167859057217260385202372893410081857134793699003554700824150860085739671997705358328750420979230164054051525754996965164577512809671367677998692068626448333420548855240939654703241354285357654025061682942939673155739922323592554126296919638715961433800760143002122654364567762495417275580395242973767355674459444266477853098543447709184288940419530773789950171577654344661362755423416642476684160932518530121833945868546949654440885235080175908115419138345976468082187950417775152220757446806144250152569369054066775967032996852475992529531043532520272562326866459325346778210688746225762154025703681266212269767862733337575123855599372569093367296156843186809721011108184532381942525477907686144094175093526899975359982324426362789263941113082366828104484116838845981406081961157192639395522433766084829457843245163510621620097637706127939470442054595156477621898099941344075634309616483229464754577072223974839680022943220379113503728516298092868423852521343706315972149529722437717790455917497140559707687834683907347891547037040983171597148019099440553269243496778693636831907737335398441647068103984709820775962520965673529935207505535882762348100892769693278284185368696320501043515407542904989477371652767728550058066478140874381081211349857986819976701379352196865854673775580703535347172568099535060686493588543695069547938258444755269873184520176815181788976915643433050251052164678812940033929715445913092483183173130466829523729598339924567116767944604391341612644463840857344147505962518404300616729158882804039732225543703529216264803178444264471406555436359649058656670602883265115192500481979154101229768327340722209514479278872707302815801349708668062869046600512036763563683908926087657484469427731524508667932889154792550126150997518947463266855426401859947256144380130967758123479252231724202261220588179422343227775097590850338707283929805025695280369150102073236737027295258750820288936266060474847295893198833715849094031441983536261501280834271195959337640334440961018028)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [15482503036180524277303267166643252929760461776569727915772168519555956283233875904201,126832664872390854879560524842472925441419034813311132563311065844081159784441731554068172,126832664872390854879668415641591051622486492346812315989833312978074619189552304045016781,115932800009557311150534424473793881675817116262528895165985029811923440508370972747005176858663831250,115932800009557311150534424472800030201879275126178147629525581614237585685188330958861425280312002259,131243555083038394317585099745336044252062397966074685663349568902978351280701065056725118459364624086,124681802908689358848024433384693781851297260027925232559592542445027055142353163123657554190915454680,1077386947982428332946952215273579171307175317797804105335897360302400568737080033325273538607846103566041,70000534789114060435155003005517563466316995957635838952094637725561478420102431859168433449103115995,69726994904510652761896813255974162645670088811503501683925348805352177780971473130295607287401793244,7798466497908500866299784786662991341560236635621976346822585729158542430575599239592384946572793331142739679,126322240952276618155554227347356198672711244630522895814482674857169567005691939577865274648747427554,38332820833692042313439143423164556189404549428597310510545858806472540244273128700639327359925095823792790423267,7780371601230438903838571700266249541827620264261816779413361882299351004004785655403565449635552990714775269,126322240952276618155554227345920635432578807362736466595129053563059736339480499174391469610197173993,124955209249287235338570996160654069821063779871869822064697729870199364914802845985892020600348722922,126832664872390854879196550749309716208045004773249799668232886625162985145925843980240623,69726994904505182084753490904070023670453521016001840722685956742210107085917414644420645843611272947,93180765891338513237587528176884120964216797808477,16020941782597460243845834389244085620345555822481372420390491340290419114504946516778970624673639,15482503036180524277245672698890346221917892097225504021770111410570401565174296332154,1496454774608204464511978438566686694120649229806684705997785888049019,115932800009557311150534424472579160842100456166884665649435547837305342273988240965273512941273073532,8511596057678855234940785004570305919925636952851295822115463250801353260843649617984358658983918,396235088340302181137518551062478700747831552300833925682844188798826540110323903859764990913053058760188808316553040167282926512619609526816259134388780584869132617727]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 116850905727445159077788472508452118998172101141562245814403665035378808014065753942235421030510072694734461661563227108874461908388839825435341282163244231751281334186781403094230496841091636629662456747712518557595915133965010467380048829669930172895738259046780686820304583495920771907864296153986498618853360295531590759994564674166138299627227563771380892644030268939925319652423187505510858096377164934342354719468034522640732568707531704866467446221802035114041312508308663850889756183579977418967719352539061684641937632940337935191598363379882518805426583663351854836843287899477283027477419494961630103649631093130986519609380593050243050622409363713219958201080174241402653056443047541398351797486989595742993181568683081547016975074803759521723153295584526678905455291478939900023561023626492842856334258665677695413092428310775823931787458140904286408230390748917837127033315635103633854549711917054911750694581021119932175265361907333781447607277145898176090348920149947791534206668654711394340422256623551523740809117712983045546083337903934108164662108567424763372363194554710727339499624662635713591508107241176508015829833334925250738134040778223950969254365125781668966007306326201286862003943372768631383057833059392261355676180440969483897508413748500461623617846135372374566019986471758506399284391277591853490647360434641607032214770367950893467150728752745376091787015593877467126089181381144545142870636094930801746250778359144104082963488266145457424321464087921743130173208476677786023997771171237569175313774301130683055230165568200263026087297153111835461122515018927273667224813506294497344452588516249508273262709135198834371096295598402091349690795524620225387186278378926213092218264365990761857371882454056652952944663105673245181501745431906475338920981953726349680261350368401011440599174559692176977825327070252383965419634720833697396164927417218829251259694958879881410667231097267197743652955336760779852776788210418731993502835218179628566437306750007518171441341585923298391918610629082734008877217019186957474326043989636382079138420414519348372549812766152323992782040468731445566956525647247294930780832784574900682201702975100854801864246038352905782036304563590549751220345070368269200881277036125676547423523305039863823966968320910139359073936687630346132318750895670317309195814690573012609965296108503455007882399909380631938899179096160794145503758034166929315794992377950836278682774582095928899051784188681719978709730219914755869013001098057107930024037239365441416439589454476850227974897388396454085240177579730066056899790875702416111839999634803387655362256185964867294576447962962763002749948861943183417860985495363868369432765174543245989616086073847085151197868500858788096612692813908748062732533515802247730826005546287743862270204622949838037618105893182190478570405842951555747267609216970458482842217984259350085111808154766867224785100506487534123013942488929217)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1889953983908755404937215905626262965918257903654125327886202600569836995042462189]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 494 s28 18432 (Replay.Compact.unpack 494 18432 4015425769855377372012185743430995589987972169240317348773451352110512718837299651377889645060986862791570907325516552641073211898565575780862615952101938262013448596868035192732622296385061930682631202305305738077290241680591304231933936669050085478584138568422201329619807006390762738736412655484419460047915090036308489607901925729970215358032631123207045268348544786152595199883422876860863961719828717149121664774922102304709540959355526597014249856355038299873890805943313121380601498112578337410894814374981916948305767466751108389617473002220267590606458143521128442526538764985804609587403750813378287128746740557952561270810333401099022039330981814236385181369210324831928724356476640746196207749400189637254456997574081684475646184564033057159231418444439689277977029887239865943828882302868972269782302466316748113858908052591599673911232694838202632071791583106846042359531483273775074132367029150887044621392751674899121548839832627636339177352004741743463785375105071955631550185615146739293730702469381174506907734679188150629054742419326475948213389553834294588055976520783646195305615839846031079685944171393470554494007587788847558310705144985869964878748290761948379495293345645142351100735391959914768501560472595918476510582486946768919340499629210117841034905696303831031010282305259098014171714192567475155618706798307497013981269767872149544555972421494325129137590311297136290627016325616810612047407515492320732767034754155775265854578153585537935708205971304751755710470299148804081135756390361450089061807051260441288922891019115697779773398627632949370331775288567044736778619383426614026422498376777845627043333039939686537083414563604861788705704919945466128082189380908132793510686154107130629129217705912858412840399732843565656218878470494317283908272755469786324593928951588945949598748100202085888525275698979851504447859749884208247437648088166015391551951138725935914242584811420981241699231817810836036342753680184823318751051368047292700582350683868776439616699358030829627009600590818859293789036889520086569530429787520575261378893731189977704972558803491831858584677079011266808345638550128478422166128906276123131165956386181625603780933250558640137329720907885359525053023970459388103315971481720158653818907773734469486423552678966930831728152124669152301093365741334086176245365660311679081907429027278123779170821625887038124961024716445143114033083258501599599618276550832516761917104769659107180454100716888292884465475187634537882914162278680351097871900198879707751916038468043738119589088822834341320630154019015723781671309214850180303795848975971815859422492)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61516314523988473874614208984878311316438277793651251407949805131401751953416 := by
  have h := step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))))))) 18925
  rw [show get s29 18925 = 61516314523988473874614208984878311316438277793651251407949805131401751953416 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61516314523988473874614208984878311316438277793651251407949805131401751953416)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = false)
    (b38 : f 38 = true)
    (b49 : f 49 = true)
    (b60 : f 60 = true)
    (b61 : f 61 = true)
    (b62 : f 62 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b120 : f 120 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61516314523988473874614208984878311316438277793651251407949805131401751953416 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61516314523988473874614208984878311316438277793651251407949805131401751953416 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=72 ∨ z.val=77 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=240 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b60,b61,b62,b65,b76,b77,b86,b91,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b38 : total t p u 38 = true := by
    have eq : total t p u 38 = true ↔ (∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 37 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 37 (by decide)]
    exact eq.mpr (j4.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b60 : total t p u 60 = true := by
    have eq : total t p u 60 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact eq.mpr (j5.mpr trivial)
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b62 : total t p u 62 = true := by
    have eq : total t p u 62 = true ↔ (∃ i, q i = (fun h : Fin 6 => (61 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 61 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 61 (by decide)]
    exact eq.mpr (j2.mpr trivial)
  have b65 : total t p u 65 = true := by
    exact unit27 (f:=total t p u) (x:=slot 0 1) (portPin (p:=p) (d:=u) (t:=t) hp 0 1 (incl (by decide)) (by decide))
  have b76 : total t p u 76 = true := by
    have eq : total t p u 76 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j1.mpr trivial)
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
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b113 : total t p u 113 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 1) (portPin (p:=p) (d:=u) (t:=t) hp 48 1 (incl (by decide)) (by decide))
  have b120 : total t p u 120 = false := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = true := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j0.mpr trivial)
  exact block27 (total t p u) result b1 b9 b13 b22 b36 b38 b49 b60 b61 b62 b65 b76 b77 b86 b91 b112 b113 b120 b125 b127
