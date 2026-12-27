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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37933755179011)))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4276487) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 3 [4, 7, 11, 19, 35, 67] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 0 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 18143619719177) (leaf 44535120011273)) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 36, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4260111) (.fork (leaf 4342031) (leaf 18143082831881))))) (.fork (.fork (.fork (leaf 79716807745551) (leaf 44532435656713)) (.fork (leaf 79716807745545) (.fork (leaf 44533509529617) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 24, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (.fork (leaf 46732801122309) (leaf 683387635040142857783157604356)))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)) (.fork (leaf 4227349) (.fork (leaf 4325653) (leaf 4342037)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [14, 2, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374805) (leaf 30238247673863)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423)))) (.fork (.fork (leaf 4260119) (leaf 4325655)) (.fork (leaf 84114854322197) (.fork (leaf 35737953378329) (leaf 85216110813211))))) (.fork (.fork (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 18143888236557)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 27, 43, 59] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 76] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524)) (.fork (leaf 4325661) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 34636831121435) (leaf 17044242358287)) (.fork (leaf 34636696870927) (.fork (leaf 18144022437905) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 18143888220177)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (.fork (leaf 4342049) (leaf 4374817)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4374821)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 3, 51] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 22542605918217) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4292907)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95111044505637)))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 34637770743847)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34637770711055) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4358447))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 31339772813363) (leaf 4210995)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 762606125262424593148619816980) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 65425170161703) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 66528439902263)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358455) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 66524279136309) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 31339638497305) (leaf 66524279119913)))) (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926620696633) (leaf 34638576050203)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4292927) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 46734412128261) (leaf 44535388905541)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 48933166964805) (.fork (leaf 40136939708425) (leaf 48933166964745)))) (.fork (.fork (leaf 57729259986953) (leaf 48933166948361)) (.fork (leaf 57729259970569) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 44, 4] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 52232104534031)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438)))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535523156041) (leaf 44535523155985)) (.fork (leaf 44535523123217) (.fork (leaf 44535388905489) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4391251) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (leaf 4342101) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 66528440164439) (leaf 4211031)) (.fork (leaf 4342103) (.fork (leaf 48934106603593) (leaf 66526426882133)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [43, 44, 59, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526426767385) (.fork (leaf 119305132515401) (leaf 52233044189211))))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 68725718491165)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52232909938767) (leaf 52232641437727)) (.fork (leaf 866625127531766708720460546078) (.fork (leaf 4211039) (leaf 4366867)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))))) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4243813)) (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 65427854876711)))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4391271)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66528037642313) (leaf 66527500509225)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 58830516477995) (.fork (leaf 59930564993069) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 61029808201775) (.fork (leaf 4334095) (leaf 65428794531939)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 67627683438643)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159669)) (.fork (leaf 68727329415221) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 70926889590901))))) (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 926053502972486242928262037558) (leaf 4358519)) (.fork (leaf 66528306077753) (.fork (leaf 66528305946681) (leaf 931005867666333555936184696888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70927023841403)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 108311895646339)))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 91819355463811)) (.fork (leaf 109412615250051) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 92919001325703) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 88520954880137)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 114909770817679) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 123709085196433) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)) (.fork (leaf 119311307055253) (.fork (leaf 134704470073493) (leaf 4473237)))) (.fork (.fork (leaf 118208171548823) (leaf 118207768879239)) (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 119311441272983) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4571543) (leaf 88520954929177)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 1010224360840251973481320841352) (leaf 106115288539289)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 106, 108] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 87421711769627) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4440477) (leaf 88521357615247)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 108, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4407711) (leaf 4522399)))) (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 123705863938201) (leaf 106113677893777)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 79 [80, 75, 71, 95, 111, 15] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4506023) (.fork (leaf 128105521160359) (leaf 128104447402121)))) (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4473257))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 131404458745903)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4571567)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4571571)) (.fork (leaf 99517816021045) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4440501)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 81, 73, 121, 25] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 101716973658265) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 103916399648923) (.fork (leaf 106115557187757) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 103915996946589)) (.fork (leaf 140200686117051) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 140200551866543) (leaf 140200551768223)) (.fork (leaf 141304358510783) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 89, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 87, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [87, 79, 127] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [95, 96, 127, 128] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 4473285)) (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 4587975) (leaf 132506789224649)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 102, 114, 66, 34] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 107, 115, 67, 35] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4506059)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 4407759) (leaf 4506063)) (.fork (leaf 123709085573321) (.fork (leaf 132506252353743) (leaf 123709085573265))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132506252353737)) (.fork (leaf 132506252353681) (.fork (leaf 141303419248849) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 119311441764563) (leaf 4407763)) (.fork (leaf 134705007206597) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [110, 98, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)) (.fork (leaf 123709890961621) (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 123710025179351) (.fork (leaf 123709622509781) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 123709622493337)) (.fork (leaf 123709622395033) (.fork (leaf 138003407790235) (leaf 123709890978005)))) (.fork (.fork (leaf 123709890928845) (leaf 123709890928797)) (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 4424157) (leaf 123710025195727)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699612375) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 141304358772959) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 123710025179345) (leaf 123710025179297)) (.fork (leaf 123710025113761) (.fork (leaf 123709890896033) (leaf 123709622460577)))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 127] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 103, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [107, 127, 79] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [111, 112, 127, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 133606032564323) (leaf 133606166782051))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 121, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526567)))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 132507057873069)))) (.fork (.fork (leaf 132507057823917) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 140203907735783) (leaf 132507192058063)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 127] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 127] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773452463) (leaf 141304358904047)))) (.fork (.fork (leaf 132507192074449) (leaf 132507057856721)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 127, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 127, 87] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134706483716275) (leaf 138005287166179)) (.fork (leaf 134706483601589) (.fork (leaf 1238016210762704572061983342708) (leaf 1238016210762704572061983604852)))) (.fork (.fork (leaf 4473333) (leaf 140204310323415)) (.fork (leaf 4497955) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791643)) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475)))) (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 141304358756543) (.fork (leaf 140204578824415) (leaf 140204578824383)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [127, 115, 107] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 109, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [127, 93, 61] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 111, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411)))) (.fork (.fork (leaf 4588031) (leaf 141304358904033)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141303956250817))))) (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 10 (by decide)),⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875)))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841)))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543))))) (.fork (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2089087) (.fork (leaf 2105473) (leaf 84122370514961)))) (.fork (.fork (leaf 137998441078801) (leaf 98416558759961)) (.fork (leaf 99516070404121) (.fork (leaf 137998977949721) (leaf 138000856997941)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 49 (by decide)),⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 62 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 24 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 25 (by decide)),⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138003138699351) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14362001419) (.fork (leaf 9866182672) (leaf 9663963152)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),(jointC h 4 0 7 0 (by decide))⟩,⟨(jointC h 4 1 7 0 (by decide)),⟨(jointC h 4 0 8 1 (by decide)),(jointC h 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 0 22 0 (by decide))⟩,⟨(jointC h 4 1 22 0 (by decide)),⟨(jointC h 4 0 25 0 (by decide)),(jointC h 4 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 0 26 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 38 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩,⟨(jointC h 4 0 42 0 (by decide)),⟨(jointC h 7 0 8 1 (by decide)),(jointC h 7 0 16 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 113259361976336))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 1204259) (.fork (leaf 11275493416) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13825630286)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 19 0 (by decide))⟩,⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 32 0 (by decide)),⟨(jointC h 7 0 32 1 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 8 1 16 0 (by decide)),⟨(jointC h 8 1 19 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩,⟨(jointC h 8 1 31 0 (by decide)),⟨(jointC h 8 1 32 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 105564391079976)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 16 0 19 0 (by decide)),⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 22 0 (by decide)),(jointC h 16 0 25 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 41 0 (by decide)),(jointC h 19 0 22 0 (by decide))⟩,⟨(jointC h 19 0 25 0 (by decide)),⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 113261375242286))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 13087703092)))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 105565330604086) (leaf 12214362166)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 38 0 (by decide))⟩,⟨(jointC h 19 0 41 0 (by decide)),⟨(jointC h 19 0 42 0 (by decide)),(jointC h 22 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 26 0 (by decide)),(jointC h 22 0 31 0 (by decide))⟩,⟨(jointC h 22 0 32 0 (by decide)),⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 25 0 26 0 (by decide)),⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 26 0 31 0 (by decide)),(jointC h 26 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2465803)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 38 0 (by decide))⟩,⟨(jointC h 26 0 41 0 (by decide)),⟨(jointC h 26 0 42 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 42 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 7 0 (by decide)),(endpointC h 4 1 7 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 1 19 0 (by decide)),(endpointC h 4 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179)))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3285003))))) (.fork (.fork (.fork (leaf 3285131) (leaf 3350539)) (.fork (leaf 3350667) (.fork (leaf 3481611) (leaf 3481739)))) (.fork (.fork (leaf 3530891) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3793035) (leaf 3940363)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩,⟨(endpointC h 4 0 31 0 (by decide)),⟨(endpointC h 4 1 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 35 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩,⟨(endpointC h 4 0 59 0 (by decide)),⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 0 11 1 (by decide))⟩,⟨(endpointC h 4 1 11 1 (by decide)),⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 0 31 1 (by decide))⟩,⟨(endpointC h 4 1 31 1 (by decide)),⟨(endpointC h 4 1 38 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 19932512272) (leaf 20737818640)))) (.fork (.fork (leaf 21543125008) (leaf 22348431376)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 27448705040))))) (.fork (.fork (.fork (leaf 28522446864) (leaf 28925100048)) (.fork (leaf 29327753232) (.fork (leaf 30133059600) (leaf 32280543248)))) (.fork (.fork (leaf 33354285072) (leaf 34293809168)) (.fork (leaf 2236563) (.fork (leaf 2433171) (leaf 2482323)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 0 55 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),⟨(endpointC h 7 0 19 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 37 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩,⟨(endpointC h 7 0 25 1 (by decide)),⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 62 1 (by decide))⟩,⟨(endpointC h 8 1 7 0 (by decide)),⟨(endpointC h 8 1 19 0 (by decide)),(endpointC h 8 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629779) (leaf 2728083)) (.fork (leaf 2793619) (.fork (leaf 3088531) (leaf 3285139)))) (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3678355))))) (.fork (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2465827) (leaf 2482211)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 37 0 (by decide))⟩,⟨(endpointC h 8 1 41 0 (by decide)),⟨(endpointC h 8 1 59 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 22 1 (by decide)),⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 41 1 (by decide)),(endpointC h 8 1 42 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 7 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 1 19 0 (by decide)),⟨(endpointC h 16 0 21 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331)))) (.fork (.fork (leaf 2727971) (leaf 3088419)) (.fork (leaf 3121187) (.fork (leaf 3121315) (leaf 3285027))))) (.fork (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530915)))) (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3940387) (leaf 3940515)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 31 0 (by decide))⟩,⟨(endpointC h 16 1 31 0 (by decide)),⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 1 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩,⟨(endpointC h 16 0 61 0 (by decide)),⟨(endpointC h 16 1 61 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 7 1 (by decide)),(endpointC h 16 1 11 1 (by decide))⟩,⟨(endpointC h 16 0 19 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 25 1 (by decide)),(endpointC h 16 0 31 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 0 47 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 18322096168) (leaf 19932708904))) (.fork (.fork (leaf 20335362088) (leaf 20738015272)) (.fork (leaf 20872233000) (.fork (leaf 21543321640) (leaf 22080192552))))) (.fork (.fork (.fork (leaf 22348628008) (leaf 25301418024)) (.fork (leaf 25569853480) (.fork (leaf 26106724392) (leaf 26912030760)))) (.fork (.fork (leaf 27448901672) (leaf 28925296680)) (.fork (leaf 30133256232) (.fork (leaf 32280739880) (leaf 33354481704)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 55 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 19 0 7 0 (by decide)),(endpointC h 19 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 19 0 22 0 (by decide)),(endpointC h 19 0 25 0 (by decide))⟩,⟨(endpointC h 19 0 26 0 (by decide)),⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 37 0 (by decide)),(endpointC h 19 0 59 0 (by decide))⟩,⟨(endpointC h 19 0 61 0 (by decide)),⟨(endpointC h 19 0 1 1 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 11 1 (by decide)),(endpointC h 19 0 22 1 (by decide))⟩,⟨(endpointC h 19 0 31 1 (by decide)),⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 34294005800) (leaf 18322145326)) (.fork (leaf 19932758062) (.fork (leaf 20738064430) (leaf 21543370798)))) (.fork (.fork (leaf 22080241710) (leaf 22348677166)) (.fork (leaf 23019765806) (.fork (leaf 25301467182) (leaf 25569902638))))) (.fork (.fork (.fork (leaf 26912079918) (leaf 27448950830)) (.fork (leaf 28522692654) (.fork (leaf 30133305390) (leaf 32280789038)))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 62 1 (by decide)),(endpointC h 22 0 7 0 (by decide))⟩,⟨(endpointC h 22 0 19 0 (by decide)),⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 35 0 (by decide)),(endpointC h 22 0 37 0 (by decide))⟩,⟨(endpointC h 22 0 42 0 (by decide)),⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 7 1 (by decide)),(endpointC h 22 0 11 1 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 22 0 31 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩,⟨(endpointC h 25 0 19 0 (by decide)),⟨(endpointC h 25 0 22 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (leaf 27448999988) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 32280838196))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 21543436342) (leaf 22080307254)))) (.fork (.fork (leaf 22348742710) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 27449016374) (leaf 28522758198)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 35 0 (by decide)),(endpointC h 25 0 37 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 19 1 (by decide))⟩,⟨(endpointC h 25 0 22 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 26 0 7 0 (by decide))⟩,⟨(endpointC h 26 0 19 0 (by decide)),⟨(endpointC h 26 0 31 0 (by decide)),(endpointC h 26 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 37 0 (by decide)),(endpointC h 26 0 61 0 (by decide))⟩,⟨(endpointC h 26 0 7 1 (by decide)),⟨(endpointC h 26 0 11 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28925411382) (leaf 29328064566)) (.fork (leaf 30133370934) (.fork (leaf 32280854582) (leaf 33354596406)))) (.fork (.fork (leaf 17516986432) (leaf 18322292800)) (.fork (leaf 19127599168) (.fork (leaf 19932905536) (leaf 20201340992))))) (.fork (.fork (.fork (leaf 20335558720) (leaf 20738211904)) (.fork (leaf 20872429632) (.fork (leaf 21543518272) (leaf 22080389184)))) (.fork (.fork (leaf 22348824640) (leaf 22483042368)) (.fork (leaf 22885695552) (.fork (leaf 23019913280) (leaf 23959437376)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 22 1 (by decide)),(endpointC h 26 0 25 1 (by decide))⟩,⟨(endpointC h 26 0 31 1 (by decide)),⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 1 0 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩,⟨(endpointC h 31 0 13 0 (by decide)),⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 22 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩,⟨(endpointC h 31 0 26 0 (by decide)),⟨(endpointC h 31 0 31 0 (by decide)),(endpointC h 31 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩,⟨(endpointC h 31 0 41 0 (by decide)),⟨(endpointC h 31 0 42 0 (by decide)),(endpointC h 31 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301614656) (leaf 25570050112)) (.fork (leaf 26106921024) (.fork (leaf 26912227392) (leaf 27449098304)))) (.fork (.fork (leaf 28522840128) (leaf 28925493312)) (.fork (leaf 29328146496) (.fork (leaf 30133452864) (leaf 31072976960))))) (.fork (.fork (.fork (leaf 31609847872) (leaf 32280936512)) (.fork (leaf 33354678336) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2465859) (.fork (leaf 2482243) (leaf 2531395)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩,⟨(endpointC h 31 0 1 1 (by decide)),⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 22 1 (by decide))⟩,⟨(endpointC h 31 0 25 1 (by decide)),⟨(endpointC h 31 0 31 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 19 0 (by decide)),(endpointC h 32 1 19 0 (by decide))⟩,⟨(endpointC h 32 0 21 0 (by decide)),⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2728003)))) (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 3088451) (.fork (leaf 3121347) (leaf 3285059))))) (.fork (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3678275)))) (.fork (.fork (leaf 3678403) (leaf 3793091)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩,⟨(endpointC h 32 0 35 0 (by decide)),⟨(endpointC h 32 1 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 41 0 (by decide)),(endpointC h 32 0 42 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 1 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩,⟨(endpointC h 32 1 19 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩,⟨(endpointC h 32 0 47 1 (by decide)),⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071619) (leaf 4186307)) (.fork (leaf 18322407502) (.fork (leaf 19933020238) (leaf 20201455694)))) (.fork (.fork (leaf 20335673422) (leaf 20738326606)) (.fork (leaf 21543632974) (.fork (leaf 22348939342) (leaf 25301729358))))) (.fork (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 27449213006) (.fork (leaf 28522954830) (leaf 28925608014)))) (.fork (.fork (leaf 29328261198) (leaf 30133567566)) (.fork (leaf 32281051214) (.fork (leaf 33354793038) (leaf 18322456660)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 62 1 (by decide))⟩,⟨(endpointC h 38 0 7 0 (by decide)),⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 21 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 25 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 37 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 61 0 (by decide)),(endpointC h 38 0 7 1 (by decide))⟩,⟨(endpointC h 38 0 11 1 (by decide)),⟨(endpointC h 38 0 19 1 (by decide)),(endpointC h 38 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 31 1 (by decide))⟩,⟨(endpointC h 38 0 47 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 22348988500) (leaf 25301778516)))) (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 28925657172) (.fork (leaf 30133616724) (leaf 31073140820))))) (.fork (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 21543698518)))) (.fork (.fork (leaf 22080569430) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 32281116758) (leaf 34294382678)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 35 0 (by decide)),⟨(endpointC h 41 0 37 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩,⟨(endpointC h 41 0 22 1 (by decide)),⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 42 0 7 0 (by decide)),⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 35 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 31 1 (by decide)),⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (.fork (leaf 11545476112387) (leaf 37933755179011)))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 643768717489364360317315907589) (.fork (leaf 4243717) (leaf 4276485)))))) (.fork (.fork (.fork (.fork (leaf 4342021) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39035280089091) (.fork (leaf 648721082183211673325238550535) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4276487) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 22541129293829)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 18143619719177) (leaf 44535120011273)) (.fork (leaf 57729259741193) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))))) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 668530540958600925356459376646)))) (.fork (.fork (leaf 44535522664463) (leaf 61028197326863)) (.fork (leaf 4260111) (.fork (leaf 4342031) (leaf 18143082831881))))) (.fork (.fork (.fork (leaf 79716807745551) (leaf 44532435656713)) (.fork (leaf 79716807745545) (.fork (leaf 44533509529617) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364)) (.fork (leaf 673482905652448230117843501064) (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 29139004465157)) (.fork (leaf 46731190509573) (.fork (leaf 46732801122309) (leaf 683387635040142857783157604356)))) (.fork (.fork (leaf 683387635040034771392100712452) (leaf 64327134912533)) (.fork (leaf 4227349) (.fork (leaf 4325653) (leaf 4342037)))))) (.fork (.fork (.fork (.fork (leaf 4374805) (leaf 30238247673863)) (.fork (leaf 47832447000599) (.fork (leaf 688339999733882083300511727622) (leaf 65426780774423)))) (.fork (.fork (leaf 4260119) (leaf 4325655)) (.fork (leaf 84114854322197) (.fork (leaf 35737953378329) (leaf 85216110813211))))) (.fork (.fork (.fork (leaf 85216110829595) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4374811) (.fork (leaf 18143888236565) (leaf 18143888236557))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51129505521691) (leaf 703197093815532109814848192524)) (.fork (leaf 4325661) (.fork (leaf 18144022454295) (leaf 18144022454287)))) (.fork (.fork (leaf 34636831121435) (leaf 17044242358287)) (.fork (leaf 34636696870927) (.fork (leaf 18144022437905) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342749201) (leaf 18143888220177)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 713101823203226734181224775704) (leaf 713101823203087120943374598160)) (.fork (leaf 4227361) (.fork (leaf 4342049) (leaf 4374817)))))) (.fork (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 723006552590849304252500951044) (leaf 4374821)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31339772715047) (leaf 34638307647527)) (.fork (leaf 22542605918217) (leaf 732911281978543932467369508872))) (.fork (.fork (leaf 732911281978543932467369525256) (leaf 732911281978543928618877485064)) (.fork (leaf 732911281978507899821858521096) (.fork (leaf 732911281978543932467369525284) (leaf 732911280207620468745741565960))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4374825) (leaf 32438747504683)) (.fork (leaf 58827026571307) (.fork (leaf 737863646672391243276268879882) (leaf 4292907)))))) (.fork (.fork (.fork (.fork (leaf 95111044505643) (leaf 95110776053797)) (.fork (leaf 95111849812011) (.fork (leaf 95110776053773) (leaf 95111044505637)))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052)))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 34637770743847))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34637770711055) (leaf 747768376060085867642511212558)) (.fork (leaf 747768376060085868192602570766) (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)))) (.fork (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478)) (.fork (leaf 4210991) (.fork (leaf 4292911) (leaf 4358447))))) (.fork (.fork (.fork (leaf 26941189365801) (leaf 35737416622125)) (.fork (leaf 26941189365777) (.fork (leaf 35737416605737) (leaf 26941055115281)))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 32439284441139) (.fork (leaf 63225610018867) (leaf 757673105447744466510940487698)))))) (.fork (.fork (.fork (.fork (leaf 31339772813363) (leaf 4210995)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))) (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)) (.fork (leaf 762625468075538427215415115796) (.fork (leaf 762606125262424593148619816980) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4358453)) (.fork (leaf 65425170161703) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582)))) (.fork (.fork (leaf 767577834835439091427274276886) (leaf 767577834835439091427274276902)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 66528439902263)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358455) (leaf 35737953558581)) (.fork (leaf 31339772813353) (.fork (leaf 66524279136309) (leaf 35737953558569)))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 31339772715033) (.fork (leaf 66524279136297) (leaf 66524279136281))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 31339638497305) (leaf 66524279119913)))) (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593)))))) (.fork (.fork (.fork (.fork (leaf 70926620696633) (leaf 34638576050203)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 35738222026797) (leaf 33539064504365)) (.fork (leaf 68723570860077) (.fork (leaf 35738221977645) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723570810925)) (.fork (leaf 68723570745373) (.fork (leaf 35738356244535) (leaf 35738356244527)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 35738356146207) (.fork (leaf 34638307647519) (leaf 787387293610796814962434359326))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292927) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424)))) (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 46734412161093) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 46734412128261) (leaf 44535388905541)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 44535523123271) (leaf 48934106505287)) (.fork (leaf 48933166964805) (.fork (leaf 40136939708425) (leaf 48933166964745)))) (.fork (.fork (leaf 57729259986953) (leaf 48933166948361)) (.fork (leaf 57729259970569) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 812149115899509316028228730888) (leaf 812149115899473287231209766920)) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140))) (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706)))) (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780)))))) (.fork (.fork (.fork (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828)) (.fork (leaf 822053844696854088489839919116) (.fork (leaf 822053845287203943693542834244) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4309325) (.fork (leaf 4342093) (leaf 4391245))))) (.fork (.fork (.fork (leaf 43435743043599) (leaf 52232104534031)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209980988204657079271438)))) (.fork (.fork (leaf 827006209390692394298373619726) (leaf 827006209981051255601953849414)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292943))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535523156041) (leaf 44535523155985)) (.fork (leaf 44535523123217) (.fork (leaf 44535388905489) (leaf 836910939368709853920291733522)))) (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4211027)) (.fork (leaf 4391251) (.fork (leaf 841863304062557166928214392852) (leaf 841863304062557166928214507588))))) (.fork (.fork (.fork (leaf 4342101) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625424406) (.fork (leaf 846815667870933741150711365654) (leaf 846815668756404478836625522758)))) (.fork (.fork (leaf 66528440164439) (leaf 4211031)) (.fork (leaf 4342103) (.fork (leaf 48934106603593) (leaf 66526426882133)))))) (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526426767385) (.fork (leaf 119305132515401) (leaf 52233044189211))))) (.fork (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 51133398294605) (leaf 68725718605901)) (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 68725718491165)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232909938767) (leaf 52232641437727)) (.fork (leaf 866625127531766708720460546078) (.fork (leaf 4211039) (leaf 4366867)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 4211043)) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4391267))))) (.fork (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4243813)) (.fork (leaf 4358501) (.fork (leaf 4391269) (leaf 65427854876711)))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4391271)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289)))))) (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (.fork (leaf 66528037642313) (leaf 66527500509225)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 58830516477995) (.fork (leaf 59930564993069) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 61029808201775) (.fork (leaf 4334095) (leaf 65428794531939)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 65428660183091) (.fork (leaf 67627683438675) (leaf 67627683438643))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867123) (leaf 66528306159669)) (.fork (leaf 68727329415221) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 70926889590901))))) (.fork (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))) (.fork (.fork (leaf 926053502972486242928262037558) (leaf 4358519)) (.fork (leaf 66528306077753) (.fork (leaf 66528305946681) (leaf 931005867666333555936184696888)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 137997098901619) (leaf 68727732002907)))) (.fork (.fork (leaf 68727732002875) (leaf 137997098901611)) (.fork (leaf 137997098901595) (.fork (leaf 137997098901563) (leaf 70927023841403))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889607261) (leaf 940910596906454227163330347068)) (.fork (leaf 4227453) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4325757) (.fork (leaf 4358525) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70926889590897)) (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 74225961426947)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4473219)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4571523) (.fork (leaf 77524764762243) (leaf 108311895646339)))) (.fork (.fork (leaf 960700713901814876047806603268) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 91819355463811)) (.fork (leaf 109412615250051) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 92919001325703) (leaf 84122371432581)) (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 92919001391241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 88520954880137)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 111610833232003)))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985462536780692576485103419406)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4489615)))) (.fork (.fork (leaf 114909770817679) (leaf 88520417943569)) (.fork (leaf 990414902064898750246514917392) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)))))) (.fork (.fork (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 123709085196433) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4571537))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 99516339658901)))) (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136283269)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1000319631452557347465475424276) (leaf 101716973527189)) (.fork (leaf 119311307055253) (.fork (leaf 134704470073493) (leaf 4473237)))) (.fork (.fork (leaf 118208171548823) (leaf 118207768879239)) (.fork (leaf 1005271996146404660473263865878) (.fork (leaf 119311441272983) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4571543) (leaf 88520954929177)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 1010224360840251973481320841240) (leaf 1010224359954776731096469012504)) (.fork (leaf 1010214688548219814063071363096) (.fork (leaf 1010224360840251973481320841352) (leaf 106115288539289)))))) (.fork (.fork (.fork (.fork (leaf 123709622067353) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (leaf 4571545)) (.fork (leaf 87421711769627) (.fork (leaf 120407194820635) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4571547) (leaf 1020129090227928585098253926428)))) (.fork (.fork (leaf 4440477) (leaf 88521357615247)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 105014032031887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 1025081454921766890906921844766) (.fork (leaf 4407711) (leaf 4522399)))) (.fork (.fork (leaf 106113677910169) (leaf 123705863954585)) (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 106113677893785))))) (.fork (.fork (.fork (leaf 123705863938201) (leaf 106113677893777)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 106113677861009)))) (.fork (.fork (leaf 123705863905425) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 124805644050563) (leaf 124805778268291)))))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517413499013)))) (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 127004935774343) (.fork (leaf 1044890913106887354177939357734) (leaf 1044890913106860332580175134758))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4506023) (.fork (leaf 128105521160359) (leaf 128104447402121)))) (.fork (.fork (leaf 128105521160329) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 4424105) (leaf 4473257))) (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4571561) (.fork (leaf 102816082665643) (leaf 129204361732267))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (.fork (leaf 95119232573485) (leaf 130303739125805)))) (.fork (.fork (leaf 97318390243373) (leaf 103915728511021)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))))) (.fork (.fork (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045)))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 131404458745903)) (.fork (leaf 1064700371882245078263190896686) (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)))) (.fork (.fork (leaf 1064700371365736244199323451438) (leaf 1064700371882249584611865968686)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 4571567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 1074605100974805312646807699506) (leaf 4571571)) (.fork (leaf 99517816021045) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684)))) (.fork (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 106115288703145)) (.fork (leaf 106115288703129) (.fork (leaf 101716973658265) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 103916399648923) (.fork (leaf 106115557187757) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 103915996946589)) (.fork (leaf 140200686117051) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 140200551866543) (leaf 140200551768223)) (.fork (leaf 141304358510783) (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688)) (.fork (leaf 1109271653573455062324326301760) (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4571585))))) (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1119166711812874212685653246020) (leaf 4473285)) (.fork (leaf 1124119076801860423673539772486) (.fork (leaf 4587975) (leaf 132506789224649)))))) (.fork (.fork (.fork (.fork (leaf 1134023806189555049689116655690) (leaf 4506059)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 4407759) (leaf 4506063)) (.fork (leaf 123709085573321) (.fork (leaf 132506252353743) (leaf 123709085573265))))) (.fork (.fork (.fork (leaf 132505178595473) (leaf 132506252353737)) (.fork (leaf 132506252353681) (.fork (leaf 141303419248849) (leaf 1153833264669805403740172337234)))) (.fork (.fork (leaf 119311441764563) (leaf 4407763)) (.fork (leaf 134705007206597) (.fork (leaf 1158785629216065251710269030484) (leaf 1158785629363652716749034520660))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)) (.fork (leaf 123709890961621) (.fork (leaf 4473301) (leaf 1163737994057486516208356474966)))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 123710025179351) (.fork (leaf 123709622509781) (leaf 119311441764505))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 123709622493337)) (.fork (leaf 123709622395033) (.fork (leaf 138003407790235) (leaf 123709890978005)))) (.fork (.fork (leaf 123709890928845) (leaf 123709890928797)) (.fork (leaf 1178595087880760525202285363292) (.fork (leaf 4424157) (leaf 123710025195727)))))) (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 140202833862863) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699612375) (leaf 140202699579599)) (.fork (leaf 140202699579551) (.fork (leaf 141304358772959) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 123710025179345) (leaf 123710025179297)) (.fork (leaf 123710025113761) (.fork (leaf 123709890896033) (leaf 123709622460577)))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (.fork (leaf 133606032564323) (leaf 133606166782051))))) (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))) (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 131407143526567)))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 132506789388489) (.fork (leaf 132506789388457) (leaf 136905372803241))))) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 132507057873069)))) (.fork (.fork (leaf 132507057823917) (leaf 140203907735787)) (.fork (leaf 132507192090831) (.fork (leaf 140203907735783) (leaf 132507192058063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (.fork (leaf 140203773452463) (leaf 141304358904047)))) (.fork (.fork (leaf 132507192074449) (leaf 132507057856721)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))))) (.fork (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) (.fork (.fork (.fork (.fork (leaf 134706483716275) (leaf 138005287166179)) (.fork (leaf 134706483601589) (.fork (leaf 1238016210762704572061983342708) (leaf 1238016210762704572061983604852)))) (.fork (.fork (leaf 4473333) (leaf 140204310323415)) (.fork (leaf 4497955) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 140204578857083) (leaf 140204578791643)) (.fork (leaf 140204578791611) (.fork (leaf 140204578791547) (leaf 140204578660475)))) (.fork (.fork (leaf 140204578398331) (leaf 4465183)) (.fork (leaf 141304358756543) (.fork (leaf 140204578824415) (leaf 140204578824383)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 140203773386943)) (.fork (leaf 1262776220732490710621275799678) (.fork (leaf 4407807) (leaf 4432411)))) (.fork (.fork (leaf 4588031) (leaf 141304358904033)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141303956250817))))) (.fork (.fork (.fork (leaf 141303419248833) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085)))) (.fork (.fork (leaf 1171471) (leaf 1220629)) (.fork (leaf 1237015) (.fork (leaf 1286173) (leaf 1302559)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1384489) (leaf 1400875)))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))) (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))) (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (.fork (leaf 1777753) (leaf 1810525))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 1843297)) (.fork (leaf 1876069) (.fork (leaf 1892455) (leaf 1908841)))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543))))) (.fork (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2089087) (.fork (leaf 2105473) (leaf 84122370514961)))) (.fork (.fork (leaf 137998441078801) (leaf 98416558759961)) (.fork (leaf 99516070404121) (.fork (leaf 137998977949721) (leaf 138000856997941)))))) (.fork (.fork (.fork (.fork (leaf 138003138699351) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14362001419) (.fork (leaf 9866182672) (leaf 9663963152)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10939924496) (leaf 92368640737296)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 100065222246416) (leaf 105562780467216)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 113259361976336))))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 1204259) (.fork (leaf 11275493416) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (leaf 12215017526)) (.fork (leaf 12886106176) (.fork (leaf 1204291) (leaf 13825630286)))))) (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 105564391079976))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 113260972589096)) (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (leaf 105564793733166)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 113261375242286))))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 100067638165556) (.fork (leaf 105565196386356) (leaf 13087703092)))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 105565330604086) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 113261912113206)) (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12885450816)))) (.fork (.fork (leaf 13087801408) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 13825065027))))) (.fork (.fork (.fork (leaf 13826023502) (leaf 14227767363)) (.fork (leaf 14362001475) (.fork (leaf 116562057658446) (leaf 117661569302606)))) (.fork (.fork (leaf 2236427) (leaf 2236555)) (.fork (leaf 2433035) (.fork (leaf 2433163) (leaf 2465803)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2482187) (leaf 2531339)) (.fork (leaf 2629643) (.fork (leaf 2629771) (leaf 2695179)))) (.fork (.fork (leaf 2695307) (leaf 2727947)) (.fork (leaf 3088395) (.fork (leaf 3121163) (leaf 3285003))))) (.fork (.fork (.fork (leaf 3285131) (leaf 3350539)) (.fork (leaf 3350667) (.fork (leaf 3481611) (leaf 3481739)))) (.fork (.fork (leaf 3530891) (leaf 3678219)) (.fork (leaf 3678347) (.fork (leaf 3793035) (leaf 3940363)))))) (.fork (.fork (.fork (.fork (leaf 3940491) (leaf 4071435)) (.fork (leaf 4071563) (.fork (leaf 19932512272) (leaf 20737818640)))) (.fork (.fork (leaf 21543125008) (leaf 22348431376)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 27448705040))))) (.fork (.fork (.fork (leaf 28522446864) (leaf 28925100048)) (.fork (leaf 29327753232) (.fork (leaf 30133059600) (leaf 32280543248)))) (.fork (.fork (leaf 33354285072) (leaf 34293809168)) (.fork (leaf 2236563) (.fork (leaf 2433171) (leaf 2482323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2629779) (leaf 2728083)) (.fork (leaf 2793619) (.fork (leaf 3088531) (leaf 3285139)))) (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3530899) (.fork (leaf 3580051) (leaf 3678355))))) (.fork (.fork (.fork (leaf 3842195) (leaf 3858579)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 2236451)))) (.fork (.fork (leaf 2236579) (leaf 2433059)) (.fork (leaf 2433187) (.fork (leaf 2465827) (leaf 2482211)))))) (.fork (.fork (.fork (.fork (leaf 2531363) (leaf 2629667)) (.fork (leaf 2629795) (.fork (leaf 2695203) (leaf 2695331)))) (.fork (.fork (leaf 2727971) (leaf 3088419)) (.fork (leaf 3121187) (.fork (leaf 3121315) (leaf 3285027))))) (.fork (.fork (.fork (leaf 3285155) (leaf 3350691)) (.fork (leaf 3481635) (.fork (leaf 3481763) (leaf 3530915)))) (.fork (.fork (leaf 3580067) (leaf 3678243)) (.fork (leaf 3678371) (.fork (leaf 3940387) (leaf 3940515))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4071459) (leaf 4071587)) (.fork (leaf 18322096168) (leaf 19932708904))) (.fork (.fork (leaf 20335362088) (leaf 20738015272)) (.fork (leaf 20872233000) (.fork (leaf 21543321640) (leaf 22080192552))))) (.fork (.fork (.fork (leaf 22348628008) (leaf 25301418024)) (.fork (leaf 25569853480) (.fork (leaf 26106724392) (leaf 26912030760)))) (.fork (.fork (leaf 27448901672) (leaf 28925296680)) (.fork (leaf 30133256232) (.fork (leaf 32280739880) (leaf 33354481704)))))) (.fork (.fork (.fork (.fork (leaf 34294005800) (leaf 18322145326)) (.fork (leaf 19932758062) (.fork (leaf 20738064430) (leaf 21543370798)))) (.fork (.fork (leaf 22080241710) (leaf 22348677166)) (.fork (leaf 23019765806) (.fork (leaf 25301467182) (leaf 25569902638))))) (.fork (.fork (.fork (leaf 26912079918) (leaf 27448950830)) (.fork (leaf 28522692654) (.fork (leaf 30133305390) (leaf 32280789038)))) (.fork (.fork (leaf 33354530862) (leaf 18322194484)) (.fork (leaf 19932807220) (.fork (leaf 20335460404) (leaf 21543419956))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22080290868) (leaf 22348726324)) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (leaf 27448999988) (leaf 28522741812)) (.fork (leaf 28925394996) (.fork (leaf 30133354548) (leaf 32280838196))))) (.fork (.fork (.fork (leaf 33354580020) (leaf 18322210870)) (.fork (leaf 19932823606) (.fork (leaf 21543436342) (leaf 22080307254)))) (.fork (.fork (leaf 22348742710) (leaf 25569968182)) (.fork (leaf 26912145462) (.fork (leaf 27449016374) (leaf 28522758198)))))) (.fork (.fork (.fork (.fork (leaf 28925411382) (leaf 29328064566)) (.fork (leaf 30133370934) (.fork (leaf 32280854582) (leaf 33354596406)))) (.fork (.fork (leaf 17516986432) (leaf 18322292800)) (.fork (leaf 19127599168) (.fork (leaf 19932905536) (leaf 20201340992))))) (.fork (.fork (.fork (leaf 20335558720) (leaf 20738211904)) (.fork (leaf 20872429632) (.fork (leaf 21543518272) (leaf 22080389184)))) (.fork (.fork (leaf 22348824640) (leaf 22483042368)) (.fork (leaf 22885695552) (.fork (leaf 23019913280) (leaf 23959437376)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25301614656) (leaf 25570050112)) (.fork (leaf 26106921024) (.fork (leaf 26912227392) (leaf 27449098304)))) (.fork (.fork (leaf 28522840128) (leaf 28925493312)) (.fork (leaf 29328146496) (.fork (leaf 30133452864) (leaf 31072976960))))) (.fork (.fork (.fork (leaf 31609847872) (leaf 32280936512)) (.fork (leaf 33354678336) (.fork (leaf 2236483) (leaf 2236611)))) (.fork (.fork (leaf 2433091) (leaf 2433219)) (.fork (leaf 2465859) (.fork (leaf 2482243) (leaf 2531395)))))) (.fork (.fork (.fork (.fork (leaf 2629699) (leaf 2629827)) (.fork (leaf 2695235) (.fork (leaf 2695363) (leaf 2728003)))) (.fork (.fork (leaf 2793539) (leaf 2809923)) (.fork (leaf 3088451) (.fork (leaf 3121347) (leaf 3285059))))) (.fork (.fork (.fork (leaf 3285187) (leaf 3350723)) (.fork (leaf 3481795) (.fork (leaf 3530947) (leaf 3678275)))) (.fork (.fork (leaf 3678403) (leaf 3793091)) (.fork (leaf 3940419) (.fork (leaf 3940547) (leaf 4071491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4071619) (leaf 4186307)) (.fork (leaf 18322407502) (.fork (leaf 19933020238) (leaf 20201455694)))) (.fork (.fork (leaf 20335673422) (leaf 20738326606)) (.fork (leaf 21543632974) (.fork (leaf 22348939342) (leaf 25301729358))))) (.fork (.fork (.fork (leaf 25570164814) (leaf 26912342094)) (.fork (leaf 27449213006) (.fork (leaf 28522954830) (leaf 28925608014)))) (.fork (.fork (leaf 29328261198) (leaf 30133567566)) (.fork (leaf 32281051214) (.fork (leaf 33354793038) (leaf 18322456660)))))) (.fork (.fork (.fork (.fork (leaf 19933069396) (leaf 21543682132)) (.fork (leaf 22080553044) (.fork (leaf 22348988500) (leaf 25301778516)))) (.fork (.fork (leaf 26912391252) (leaf 28523003988)) (.fork (leaf 28925657172) (.fork (leaf 30133616724) (leaf 31073140820))))) (.fork (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 18322473046) (.fork (leaf 19933085782) (leaf 21543698518)))) (.fork (.fork (leaf 22080569430) (leaf 26912407638)) (.fork (leaf 30133633110) (.fork (leaf 32281116758) (leaf 34294382678))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,62721974620447916003338,329669314667782341886561420658827857931,249914984625692740376979467474434691089,2416720113589386319141960028180,149555675439302476629079998582422769692,15659842670925289361162544214577207,26611551472501694385986224773140543,43974660955555465882030788471492686,4476666847251496850742612987983,204715715923834479875035254791665913938,180786690887054981592196098807461843027,2795589178279578608743152335584827031729545696354209435735,43567507215594198805125342282715225,252573765135816230549585931142220648538,42512821916204311943080085215842395,38944762048520955777485351886524515,30830520495764038548345119040770179,180786690887057399296261342489443831941,252573765106100831984798803976665862310,32886730854116157514563312765433374896712696565932,25151990491887668129870123727786158,2177945403340812686520137377560824216293563,145239412927,227315350190570389196951915106518372544,22068687851214777970012097658523882,419652076643052535437987171882588427373051198002090124963294384466,204715716399240931661029344854877540692,43567269502090665129625028923593046,196739373710084838569004015051107209560,4753999269073820604872522731865,3169205089899514502266808701274,281811994949073091083036218040371122523,139864740188,271180037251692689122361962511932854621,140940972382,145237709151,297766625527204496884829708158133866848,281815159004971260743622292214492959074,252573765135816230549585931148931764579,24989711405599679413259709092335973,129130860904,2951377208353343733151826252137,149531234666,129667010923,139865002348,212692057483959033993285391561339703661,133428187503,3347527697054309484932488565104,129667797362,146311647603,142013272436,25963385923326578785330459764068726,42918648374063510722972253082227064,3288099320137791868688260272505,3288099321908733349556975440250,1484759985806680735895459857299617038740705919328588156,3723878398533872701730916635007,3268289863133344097525284802944,28337441763843861025154,1889944935994906236402702948397584856952288184794319051503987087310676492560896422,3437789811859886376297590175659498869813271911998375370191125153616303,212692057929625910616795628322530791859,212692057483891333409445156183183167924,2206991148294064896001969964121238533673771585601999573429,28162468498567314608471553005337997060953178338031285154069878482096099794,88065509970098965409136264630446861095278925484512,122301957889589233436225337918140748261,169494825166450696358620714851479818729,174180723989538744430637917234452579933948599151316132954169227808907372682729351452646353396009595359383131061467863983257133306230801011199]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 14945302286541077775745778162827834577365715053900901386139409703462646362332211170993816251306153016522786968199222981817109349376373946572177491035109638167035233621010297601215105777786563884588475249355813665079411323218284549327910760591692822734646605019296824651231295716786475911324182241559530813110130511507002346850978642415171873245043498949821955122708879730407347744756459389648200342757004514232076421821893398686393166481203907745786245183591798345965422227762594976861860864055391116232910685398362545627591707175924810423822133909542840465308112582120926167246611655679135297959144363945442694508776382034416040096557567583201119460270479641797628673148276575181981710577710568042750081396746126248047826646577155626932683195500168471442220977138253585703978665219310240208461354783834071915764571129587190668585002688983123188237794017300412770909714264723601214487073500550159293168695192727915443045933666804638670837621350800883264363220851712478498608206733958148447371638343022226656407758347408083624265188502457250103962999040948029710077097055111576316089578126376722885055009499359041890730102116087663742444779075177319834968411673636385616772093226779217197142671979951317836736614493348672921186145496170035535343728591521614520295968227750679920637915259892565103907416414794035433107747840391354486516324684300177826863511440376618690309835291081839705029431813733952629163462853276669425123325690764860871773692348731520992329788232651222456671674479682279851056746795360900652987462384832613842826534139246966599046864694488552891083208643684100675057430221820837432440392566341297511077539283959918570609667583592717288823365192334708826967264302520782078725557854594657009241256228769262043727013958867371767827692178342791034737686049456658048134049665253540612680440575458927149130599294868350476745654313884180012696570966438355917239985982769796159464602333166432751160921121324866864719728842686785944413711558204071409356734278065354172756662106700927842888919664549071820336141596384199566221598153041173563753011199218011134975363308487409202216393604463562075990071711937653386602588405947296444932070313603722021827620760865006364532387419565430178443112232948709929593351744931720022005857879556406734544220107865773172474882540345175115857868135425585774623888660375883681110290354359653445358770738220518712462549328728767377227360128402553189569013617869304840916846484030407975495936309102187505646684816912606097646992468012744402979571824233900932741588344009550539348327968098890326647789550086633356748707171437774318873164518465408025039457144810287734032069454436750752225094284294375186365397454595248186579216922657057732143620711438098289797991316195567104017646724663513181597099939033050319674958487156321824376524695047708853948698179671249049322127194246523751991371309523106267364250150444792648700023303625556051660570846980139085257486033221780907891646033987416782994291624775342710838864132089861903965906189223188079442680784340473766695365912758768564804036765250488902500470961468912187085470701863247102994635163770236771475848298774)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [39674790119581311752153971198857772,3169281252668872079474821173926,25962752021863400093065534578922155,25962752094399687139706233443357356,1644360053834124851057981014944967000494766,196739374185455023761037313553412002480,3169205088866370713557492830903,2177964678688214697677821434983189379027640,265862476172014914599720371987679810233,43162096766047774152942870219264698,24989711368122979023220606944547516,2341300877964058310528334680080217579885245,43242750948432238402841872903017151,180786690857339584946068513693184037568,271180037251692689122488069898568995521,30830530399284353119650688324735682,4199373111202938668743448072899,265862476172014914599720371986606068426,285803329829594543882776625237187826379,38944762048520955705410162441327309,2572460978400706577542990642362293544498900236276103344233384760012902451886086371460817868108954388314221583588537766607,265862475835286759219624245176182510290,25962752089563983969351706162402005,289791500535351403257753963260164870871,38332655704031982683285931384001398205945331002761363964659465550224430606332846175498278532952601837764570354393,148459852506,36348465030176330186136438178845404,34888101785837554388561591848637149,36348603640774365979220955191317215,25962752089563983807211123655054049,22068687848796335998934887491474148,41657524977320113908159717963498964063937754141416,2795589178279578608735842149644263346977369473755260228329,3961659608259324773984574608108,42594189297145527381072347183256302,35374632025900666463176820036080368,249914984625687903935524994637622907634,4912455596463820795857493037811,18590801180215661951994454064405086324867438716163829717279831107709351642245729080393242056430326,44542568424457712653901311507501816,113278777098418822272698911679437475072252835992316,2753282619418823563321563878141,40242836263157024156124961383420671,1644360053834124851059899494347431228150528,212692057454248473050364196373801210626,23447356888771741744569669006988037,41945152189828673927506035142103814,38133366589275718217158620500136714,24016036850396227171037260188619534,2733473160643470340087429075727,204715715923870748239973569215937516305,30830976061325863755319076650914580,2693952182760441666778899550999,4912454387537965143628763894554,18323802800725548191695076351133892310542100650869248121036450906731574176523149011640371795563293,30830530399284353119650679734309663,38944762048520955687408959950426913,38944613459448024221507322953863972,26611551472501694331934218119287589,3704068939758483449699226030887,24502874109260193320881697697501993,148460835626,24502874146735860711267074377716523,4679277017993579191896053456575218602962824181841474933355180366034013110223693433267565688678051685425320751,220668398984582678007402633110841856818,220668398984575424452448907742681633587,22392612138036380899976930207601460,3723869935167475475813290906424,38944762048520955687408947063329593,30506011845625926320801133582652219,24015571422417713554258430401975102,40242836263157024156072184019194689,26936099741556029352577140663915333,24503042583951422942627205405414214,265862475865002157194043504385235358536,180786690877146625427060612515202601802,25962752089563983933327306921513804,38332637320199482308652089210156557642752771226453983067076893455223484506064817628507248212459253554686889923408,180786690887057403723516010550748517201,30506011845625926320801136804270930,32453915510862602248077773164024660,4199373112531194322840518398807,42837340469862738669863241236419422,5189572799381311270169442849633,43486615319706200879726026239841122,18290428003289284149517922702281093942090657494683593436400760271308681458556992286581137818620775,18423927193034341029667611558916690949253326527330884234522450371797570191418282320957572949054312,45434994447018386152554990564086635,138791064428,138792375149,138791195502,138791981936,138792113009,138792244082,138792637299,41944676733798531495709248820712308,41944914447302065171209562179834741,139867362166,139865789304,42269195287456958222492404841288570,42269433000960491897992718200411003,145237447548,145240331133,145236661118,145236923263,145238758273,145238889346,18056804421235434431395698637862698296216762585574666524793070705753796710800568942887501534696323,18056804421235434609255967203168799179555986687550834539687802595453126176049734726422376340362116,18190303610980491311545387494498295303379431618221957322914760806242685443661858977263936665129863,44218049870799285927118155486925704,140938351499,140939400076,42593713841115384949275560861864845,142011306894,142012093327,142013141904,42918232394773811676058716882441105,143087342482,143086883731,143085048724,143084983190,143085179799,143085573016,143087014809,143087276954,43242988661935772078342186262139803,144158790556,144158921629,144159314846,144159576991,144160363424,43568240126875587017214257424110497,147384472482,147385389987,147386438564,147384996773,147385914278,147387487143,147384341416,147387093929,148458673066,148457952171,148461097900,148458738605,148459983790,18457301990470605071844765207769489317704769683516538919158141007220462909384439046016806925996975,44867086978116139380684467528078256,149531956145,149531694002,149534315443,150607008692,150605697973,150605435830,150606222263,150606418872,150605632441,150606549946,18724300369960718832144142921040683332030107748811120515401521208198240375107019114769677186864059,18724300369960719010004411486346784215369331850787288530296253097897569840356184898304551992529852,42269848960903835281478738002482109,42594367514562262008261894023058366,43243404621879115461828206064210879,127616597381139409817474135336864093120,41945350216704183943947613135672257,42594387324021037397513925176824770,42837994143311386508185462827783107,127618544730145851462618919374583894980,43162037289307330768059620097659845,42513000181990477314493308056507334,8762595218031459531729805416698823,8762595218031459531729811590747080,8762664557181212124314915003831241,42269611266746657269405941041075146,127614650230198544068040666104337929163,136919246339342239578329906315002254284,43163225779453746131677400647472077,43487744333112172858460556668048334,42270799756893072633023721590887375,151547569558994949788781544544769545168,43487764142570948211683791339721681,130277974990531682693623483478663369682,130279922101853633253984182421229278163,44217831937731452542039522345358292,44785759216092179555256897719178197,43893333193531506056603218662593494,44217990394058842542234905365320663,34401264526974030852492955592594392,25963197756440607443559670334100441,40242836246231619887554211526120410,13484457172467236419661342872625630121968255335074679530083682472996006329778488612704439926625243,1654200044841279891913766351333265326332221804728018136236687498322330634754791654560664490972,14485701096053457702839214039574165072933536677563711012572579176697266347770695288811895518237661,26936753373896771997326899487871966,127415866278001973199148879272218480571449665823920478231738230272266876732238851082125184520136266719,36672854840490146402280107889759200,2931508511770125558515583161313,37159692081219339868212979138925538,26936753373896771997313700248064995,32291636424574613711617968346076132,3169281252668908119266956415973,3169281252668872081673844429798,2852329912262680086762054226919,2852329916837526664636671988712,4437086614293784211702045217769,4437010451524426632295009489898,4437086614293820249297304687595,30830500683885788332523516058833900,3723878398533908730527935632365,3723878398533872701730916668398,3723878398533908756916214698991,4952064843050818288247934424048,3723869935610413541557664486385,3763492480381300689683561190386,3466384448821147227396076671987,2674044787859293618926168249332,4753961791930654664802058638325,4753999269073784576075503768566,4912455596463784758257938600951,3941850147122770305940413682680,3307908780684068547398021354489,3307889435804919377075756274682,3307908778618033211142551573499,3723878398533908756920509666300,2931567749578026538715247285245,2931509719957967308410813944830,3248480404358026903089242706943]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3705792343715226327542170884486885214980102011880053243223134748911398626684473421582583698254280664776802155461914038141632348935303286730455957279250057986216076223322719495162017233548690290509558368259281480229191249494187363732843912918376311620762735713901018649702206079367243204383207663066914008614961067172267717344403696561339799439883601980881112082502867823004041403760347947069301794443497165158016061198138725381793174940459523592077764357031889507340239702322027847558828778706054678847421955426105422114759501631915105414681723116664729997342364122957107649947897862303868683499468652600769244702474744274933949844876087030250061280818509785747203555421965622088380607960308938773651131690125345031624589061824574382006657167108084554085833071666101313702567168317518914933938273471084774040949338086478461065910349671183465416817247996023536086061832654417496174693321030627253505645695403385538359821366285710053676216554213342693502145245300223381883368977658725811318639987786113920062256806596741582333083432048583674649963692266423387203801898503146754777883738876952880174694382751011523778594374607205473020380117008670808635212303431194704387043185098696857933735789585277129746099126443888545776237560571977263618488840449516487249468218093071259115983577910504492491945577674818867775728465019195385720343126449739220631796141528918558419908424755541644191686800625244778215716504769135422301286080755776460484893293042046442744471440790845882424968619564177699594726035128393306788355375394324462685484815772022294453703897931389025432503203853504198660357074445338980554471079887378244307382672946638244938472927294797610475415722559728730851128838100677286966705316274337801968809636193005464847495458159073631159501033728553886864715346047557173643318353825786215522065866302893239570600122156175927750524678079976656265073214343371323761248202779894650913952274662014187913566227959948339758395059479680534983293541922660959441452978634172589650368425634957483104527264135575251334429558064059344986898577740472998737335140249880759843679388774071260299791398001085039231378952123477253371913164885031647685353481919426118677527380528767578086955829075470395674258632882502977399825007576508997735701926589803015249222421118047533674081442412113890922531258773795949438384546405711638844305091750132477595915323958081713099898602086666420520261978341338334682028788907928116665022466512828530812709935566800666065946293242028597317311556374803033639899643931988448205996977987213740486277335266565817890083860397765706506546026737051543833461341064630959346445475337265970689958327999607930643873189218864608264434876017449703256064366262030886869235058013306721935198893458370721849392283010689306211392194493777957756302730491748796830252634111930044762755599104231587413484996592150697250358235241211099191071401582159072974926035099924944253493256066597924247672983493667362377794784573520078908980553618645516967124671943712984843279627664927562178751957025286910503140682066592416296101188587286896027202607000043622090022620702495325498044115693054632659544747717996327265918618830652904164263138820934885334420938547068288600927229095487825060718033951778405261974463959664977745544262014345197798048226239936124262237715051021818590847832382382064101491177245639992907299558292156229128200392971860985140902970369907434911181079738485671024970320036205181714216093526233707424654408862248805414067166208142855451964516478710807999675711507830200522562816700760649610572244490049837740965269560483340121237851106421762214194523160275519201351311901429242675789931438169599587411815588425472477441717554698171465427722387308182693103331619235835880651088984214783626421651742309089133528915894621578670739329518131457303244993193349635433436179238132218162977655596877057545861644383930985497060566168295515513739625192060593852156876365137451333845133)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3248480404358026903088705836032,3347527697054273456135469601793,5051104882929962842485103203330,4575714142308998702820923479043,3288099321908733349558586053636,3288099321908679299764377228293,4753999269073820613670764811270,4753999269073820613670763238407,4575714142308998702820921644040,4575714142308998702819847902217,4753999269073820613668615754762,4199315081582879438439014732811,4199373110022220940639400629260,4199373111202938668743985861645,4912455596463820795851050587150,4912437462133768681051288769551,4952064843050818288247933375504,4714380351523042100809141457938,4833217761362263787724288037907,2733473164185245202239662986260,4437086614293820249295157203991,3169281252668908119269104423960,3307908780684086572791647114265,3149471793893482829642153792539,2931567749578026538715785073693,2931567748397308810611199841311,3248480404358026903089244673056,3248461060364195340917863093281,3248480403177309174984658392098,3248480404357900795702069695523,4496476307207441694694159094820,34400878289681773813847194585011238,4437085405367964597072870511655,25962722379003041012127721604518952,2931530272877618485211369182249,26936277996459205673996728802874411,4753981135186526394226968138796,26936278003712760627722096963097645,40242836263157024156124960578114606,30506011840789484866328297576567855,181245115454917082018488752111769658049384592708657,265862475865004575045682733644121642035,34888101768912445249870628528559156,26611551472501989533895802172478517,26611551472501989515868194491077686,354244615838900883189965544579389297720,30506011845625926320801142173078587,38332820835931240276318705916134072063607895481477740390997646074546272833218687784377895588992306376216196256830,353584789282056866021444330250694628416,4679299418448637729042810780778081349205347252533288242498388447143396707711591192205225430901394603069510722,24015403025096113002293316307948612,34238985495089327314007140776121413,26936753373896771997313699174061127,666203901988597333461456403731329016172330317375799784697855095558564518160325615522374840066757127406930471134794827,22474038970323070320516673907528781,2232718262727476550284806942119835051771270284910356029147816437482123526400602502082771129424,2814898823222011153470953464510555282019409,265863855375867962913309200399693517906,372203474579307724337596985681841820756,3479275619725248328983523385117586881175983190,212690516020761455292052988652118086746,4753999269073712500876392698971,26611719851690145441419647567271004,30506011840787713996916018015605853,1341079759840499971006083916684386130050996685400183902,26611719851689850257485671195481183,2874788520043643710325391624171279861748832,2232718262727476550286021770821313765871833630444931428680453834829743030228262083508157125730,157122042436485520159703673733862617460938336801891,4282233127266247505560042566729314347337978980,25962752094399687247816819930993765,25962752094399687247816819124769894,25962752094407951443202838046872679,3961659608259324773984574411881,220661827315512460072524664324437185647,25962752094399687139712835882325104,30830530399283615249887734573470833,571200807860544334948248712960842114619485373759945670575583540775636365994103202303169639707015808914546,41378651200962255605644569186604151,153389468630718208672924818809938367809938543242905247261409709736211170754258130130384402592353588346,2945653665003042088581688901435088437089403,204715715834672574343773432228915319933,34888101768912445249923409650324606,265862475865002155865607695309296112767,204715715923870747649659740058528388226,174443973988401363246565036099699655027577094983116954663274222724,34238985495089327422093531833013381,151202217905935196748552316582820746444585373812012034824983939129801217755058754207160889415330534535,34401264526974473646414915732411528,27748455804794756830026510030836876,36348613619248819020188510105638032,269408099156990343750078204944663368059641247310124177,341258444614200906683808091031364788934652587824747667,14118578323756256644840145932418687468257250224455755995097944631030908556641678712317539992573080,38944762048520955777469957113123993,24015571422418008684149211246236826,2901980534962489597410538748409165874566299,30506011840789484884347094132561052,25962752021863252519134941309998238,1677031148742631301095789977472634523882656,168818248102473925805772363052738967083143930451105,2931567749430542671314674816162,2931530272730134617810258924709,107672989922924603427946649144337168615704443799778809363174568,2931567750906282192812317611179,265862475864986437616253205729169937581,13471261792859106092296916727057369904702592174,3248480404210543035688134415535,24015403015424558925480083706877105,180786690857339584945564070951157765298,927979741990246994051872657329476851238452351249618099,22068687851214777970012093631698100,348928272010818129802198241841128772792,30343732754499725478461787961136313,40242836263157024156074383580239034,40242836246231324307301269463536827,26611393006504373730557868005102781,1595459959802725429652189596414422045134519129371415743,38944762012252443247225932884710592,3248480404358008888690196354242,397739251164516792961963206,18323802800725548191695076351228263642811131460561881430898214376486986541640405547014269452784840,1030085803425866628615685379275,11683460271360928952060639893886158,18057399242704020975247519925549856760013527392442133473648300149323008827133048919223426154075343,138253991962742876746046859520825103569,18323802800725548191695076351133892310542272302344273390650007376170955766804400161218025666745555,676050796176288810742276369771621314889869868464509630307574330980308543491295114031132300258619926228953767627298004,680998442652907451917472403871110249733397890382104200879354932382543789857995758263675953374129137838406708658017493,354245183993966258135752028319805183194,4282233123276535247531950838859133605558686939,2814898825899734948486219871193763530478812,236968727547448260767086522290024252662352056466834517009813837025,289791500574969112473386972039515608290,289791500535351403996074101564446774500,247185130924579631533460635167014123670403641039004634447213055798330400057935928995452135,3971604240612295381216374363369,36348603640774365979214356245157099,180786690877151461277913056608269047021,36348613544294975266037752501409007,3307889435804919377075757356273,285803329829580036330057194135986017523,36347989618887069809970807240135925,200727545634048443732645679314963469560,36348613544293647100473241506714873,180786690857339584946068513695331816702,329669314667782341296247521126498342149,22068687852419423748623281525495047,36348613544293647100473243922863369,281815159054502161532197105640876184842,24016086405474498940258565040117004,24015403015424706445376282910921999,30830530399283615249872344632399120,329669314529122173022133540928552867089,24015571422416532836517127920325909,353584464743682867896637870471059150102,196739779833647096794409754901029819677,13046170502201543743410023302569245081415803335084165371168,22068856289649154070303106226591014,40242836263157024156127160138372392,24015095995414188626730668753360169,34888101768912445249923405085906218,252563705030939839788697532302248219947,25962752089563983933305310782461228,1484759985806680734566151157740959291026104797602682159,30505942512518736502702754286441777,40242836263157024156133766066607410,26611551472501694331934220267066675,3288119872614595078127415235896,522114914739562733820988020008984116380734110512890624755471110179989535725611560607753251590899687214624022691157308,24989711416483701102559725712348478,26936099727048771907200412662764864,24014927634359919941346655232824646,354245183993957794326849152608494523720,180789044280397931634582743388680099146,41378651200962255605622568215614796,57868744179562830861597193530148325863003932300853175597429772981887112526,13732644744761057487684877235055609299272695569891447608658,180786690887050145888953636101090940244,18724300369960718832144142921135054664299138558503753825263284677953652740224275650143574844085590,348267877318712142683245419468543038808,351586159847331051444157930458828608862,30830520495764333570149508827223391,30505942510100884899502292956058977,4679299418448637729042810780778081349205347252533288242498388447143396707711591192205225430901394603069511010,212686865157322237048653658938628543843,212686864563100137711684613937781183844,354245183993957793293813470082250151270,18724300369960719010008934614859601508488575550274489741321529447604783310349501286358914938541416,359053624936848659371365739,455767690506018993347859823,2703702151933648721566110946672,24015403004542750683273349849847153,26611551472500956462171267321206130,26167211587101283181878510598882970086290681916550500976178379581033625395220061459830,1731607411941990345099453344168748179748445135876701857036203494818411669975331416837218997624,36348613544294680064089377620137338,3723874771756449886640411514236,204715715834672573900997489475398571390,22068687851210498055109441380160896,30506011845625926320768148233295233,329669314667782337754148404206656460162,1484768754816580946555054341132087982547092554900739459,22124778551110341348594926967725187027143398791,41378651200962255659681160933905800,36348465030176330186136438178616713,36348603698803543262561294213354890,2931588303825807262225699214731,24015403025095965428340726094665101,19983809010063978008470333803460376989959361941,2700778631646068291820592621434194481288598,271179956122054274515806374113321948568,2700778631646068291820592459300206359778715,34888101768912445249659520416191900,269412849394183482057630422354510742272736904391792030,36348613544294975410161736666748320,4437086614293820249295156975010,289791500822568000662839593871653606819,571200807693592940399826902302452290695201921857207749240976996318592777372096781995850031107266490504612,4199373110022220936233834747301,204715715923878001794837172006498735526,38944762012252443193167331306804647,329669314529129429971270148265547830700,38944762031595994230822947792098737,24015571418791378817263514471896498,24989701541982181408923888724874676,38944762012252295673268945161786805,281815158925738261787795402014312207798,34401264523347696187571032771794360,5457334272644156114330808471140450862679433788233663728611945742595114673188861767099013027523415004417839352579201537466,40242836263157024156111775565616571,37484418636611283793597867059811772,3169277634155644630609611986365,4912455596463658604682418623934,3169272790188170816862733473216,2341300881777161219535163002560616954566081,38944762012252738377101307678594498,34400759437766595860423767918646723,196734181581587359190634474882099353028,4199373110760162767775937893830,34401264523347696187571036262012360,40242836246231324739686415571916234,2896650335486922270927977336381814061733323,271180036964461581656322212317681587662,329669314667782341886867595063940650447,271180767418438420582623331999615292880,351586728002387961548005855961689462226,5051103672675887553964964517333,40242826342710420034693485685020119,4753998062509238274873430644184,3248500955949368384789242484186,1676348235444394245954088388606550823215453091420083676,265865153450081387399248813215248291295,3169357424292756897252253373920,265862475835275876673440246468148991458,33103002145452433817909320525551076,372204529363633854591404245344308794853,26611551471292030678585444024489446,24015403025097441221909818387502568,3723874771756197643273661879787,5797046794722860128326353770939874973328542862633225148048680883328492,38944752128075679929761952311547373,4753998060147964961446329062895,690826548499936740446881009809175109358371888636900706574870303726091238165442001810985449100364194205334730889598452,24015571384942784033627204668397045,4753999269073820598275452966391,25962128094038233131441306458691066,9119521697984217931253167611968755167682835548946231342667948033658594307997202014925576712364548812307535358,1677031148742581717003150873458054531782143]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 812361703009889740983722745722488133056249759844003984155536560579403259839169186594460215755855747603771380878064695331194215287696124194967871591602814504319774582929177344130363315588726649281185592906411082428750520593204204616092669841837339956729265682294940099442425836713539692041874572466892214640281812976242803076157170727833824664190097265079370511700285383987969443126205572937032983428399137510799730716746344763498291573751604568154838551508781677411428891078228271495033135318778042756430643470200850398373098122791536410064070307408598717520092876962650475928888986861997125755896390518851679599676536295339254176577486206908803220021283521909423868297675781121742906944783955017831490914071945676053273739388013341645550190076191459515752383198226774333604048429943314796166431064380565068830391740804244050184718381022205077519072831363950930852045889510108272901882401865497229271090123851810822830214986655121135006262814861944616709200570375717231873998218121145087578472136280127004350410002127504064256966633629238637295709906568410718728226152196587836878508497101554185642748662745645023491900169206568591294870075949570270775985328296356865085194674429960834632955333657566533520152225419106276928981645218679238870669512764126747802309439245791952929893392726437108305760888123205203915917158906879717555860079118825872064902832754883068570005611081970326498950014864798644653195576401924194698537147309671927794509410956629552418234913118031978556904029517620407776352446772949906710075760579150751162698992192341522629946762940350864687754469731761940592908669119680476155935102910412982856503678459999912490339743169397073744932935419948804242432063093854856569141799247795250720298669291846056394796971190269457926303522731676867767722552113372413160816864571958179467872889353758172517825800400682283593342216202061546932230623570758488191450684714445574639743796032756294018198675346328794407681261790086998113806459884911641372510345967810210296257155529916603428860621653655690542679599454265634517648320911468885441624474259444509536112211602290828825298168283598178966673434194630923098417179051830333287978205124569242122007522450774366863982461762983167085581621110963097304760931152259603965731474618587275784495037322345844318403930177636954927811647894935549181783045246143360251892257430775469574857256068125571119602829680055716178012885509710849447640912934539821267316749950750346943304594799336599750172012567326155598340763628594373758995076445176696734634179434098878342295843436912015294848586835101458866138265887332198624192801197600648008719758070426375599468567195588440736945001686131147919852525481057616346046050781250845996767505568671408393743604636720578185464120453127961636898754768940985691812211023095801391026690641005860785963184343434690539926922281867191078746263046852399146445695008381213245335618533698887987443004458600147850825782883119876487570035283460757681786457895311064492197523682836895299354935318186114404966798321977587271387206117063967819026856396210334895859996680057431931592376873715615228611634598715946255009865603844947643933887943002971264069255606665889151352809605792482814383041110106146835718312380906315334019675069167858784184296133766587601397562428242625014624175878427033623684558778508379723919644536915299652992868324286159281361933329039406559089839886345567012385903673448104228738970739727294136155908554854549151583346016255282817935155523806864779175589589945580701621521843631555965988385803806794096783071684749381696739048246421923221261062125184923905070731145979817474559896102301472684814871017503382822134631859701549488765489729364936898234706688507013797217391626399024607234300714974204378346039578246984919549221670617080653435949558968767970395196889357016314718699415643510039163797784678110139263124983759929497819976048471776568724904037172664313467810012918973759595340161854323116208086291968214064715130166297953593915921294217202109874210281287216593346640701263231621816663867961134716262384141128326030139926272368726488933986567391801430038273338459688946)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [204715716399240931513455381269547980288,30505942510100884917547477791118849,43834058120782575769092,2814868249030729350763914848906633212433925,11419206704401200025327748303118594524987528711,23366286704125035495188702297232905,271180037271470711399096540311254210059,200732819238884918937041060379077350942,151202217905935196748552316582047656490638879489813674047727512450100895257218785797906491758396675615,30173966177316849390649900781706510757776408859340108679126760149439336066874047829536,27422946905149826026989546490664482,15553694614013912744036728426784482491632039285146542752897733187532577720058155477909736758810147,484814970777868088527394340,1426203646406363384273394832933,32291636405231357677767748917237287,203386325559850936588295129537867519528,36835133924361464071286379633546793,3169277634155644652601455580718,4437086614293658086721343985199,24016086405474351366305971874010672,2931508511770089520916028692017,3723874771756197649870732564019,32453915507237153225034192329905716,5308427139790646515001352918582,5199432795414176724581936764472,5229169955971864506967905408570,5467011623058127387116320527931,5159874335076400882013458011708,5358072899601013922925197596222,5397684562711358952885683885631,5159816296010221388152397010496,24015403015424558907461287150884419,36348613544294975211994556972963396,2693952182761000181303219721797,25962752094399687139728229582411334,24015403025097441167866622859056712,24015571384942783979584009139951177,4912454387537965128235332671050,197398795728060430382278419822793561675,265862475855098636879760462186579236428,265863855375866753692341680591165986381,15577564092362419610404890259658318,15578039514540277747539672810264143,15577801776853504394489991856002640,15903073118961387047561460385584721,571200807860552498509902939729612721458791250246185905145109293269391036084476627692267190780995844544083,180786690887050145741343654714395563604,2700778631646068283358111721997798110303829,22124647882680307863585052748018757086106523223,41657524977319446616675792362226858838780171884120,181245115454917081856219623747675640653334575486553,204621648525601571337586618223614160771671452456538,163706025371154781616953599482190788302644208735836,81323718504467447932306689908609499043569069088307016308389641848368778473199741496274088914016016556120386672221,32886730854124797821054468377034102546341315057246,32887310717063413337113088666322112093838343509599,48552154674371923908196,25802961169808958981081111491353560291295230634228224815943664754207580841744084866661,43829788191502278694502,55635704398676391728743,27422946905149825990960749471700585,26773830569670458164952863059580523,8762595218031459423623622881810028,8762981469831269181649889574098541,43567606300366547082898871844705902,3169281252668782003083959244399,1604372926958157698836743419768482128931013011853153905,204621648596380969407063619046824943100202048362098,707647313808942886758588106803519180170626963419207819733783549557,2221506861433665423878507069248064891557500,24989711405600417246976269611570825,43486654931369753568252011012920971,33103021952493062383989320865027735,26611551472500956498200064340235928,30506011840789337598651277476894362,30505982130226771309921205776717468,26611551490636024402067829469484701,43242770778445114142980012639426206,271180036964461581656322210144965105313,22554891214652225171886366141912738,180786690887057399443330880924664698531,3723878398533908756912188167845,38944762048520955777485337659217578,5457522664087491142795971568525887082900389385309709946867591497832575703720452865503627575048260658350514212405250201265,44708025664204727441784599089364066987595898972151556264941201770991164591646540874886274004050914087562513643923888532461234,42270324387910902632477165697504947,147921341818760678861993563241371224442609125343473855393088856540485965758419721913071221992862095028,2896563935017990779398043879188531699062453,37159692092101738279995128829875894,4714380351523042100796253968055,36672854840489556052283616873846456,32291636424575941931260861657224889,2285681197504970586799057622349604914514406258650606084744576522352045688625103078615316272827,2177945402042579981707936028535229224818365,102286268094,36348613582981044305644446177334975,24989711416489013764852949767591620,1481004571746467187767210688394810408146629,271180767418434792034277057035974219462,25962752089563983915312908680468167,271180118381331100629990653917733328585,40242826342711010330506043954992842,3288119873500074831258585700044,350923493198474048044319940170211464912,147921341818760678861993563241923458513458321575434444848166928274612100145734303181406992394843428562,271179955834848555524960163888471217876,24015403004543193477223899436586710,36348603698803543262541502466758359,329669233399483760924227053562556225242,116933333969616434252208668891460359412122296522459,329668097554835392978500526735466338018,1287202231928277182200142455520274339261030427176408809,227315350220280950139801021908056217322,4437085405367838472092169279212,36348465030176330060011458282919662,38944762048520955777467745472911087,353584464634741726735062828236680894194,40242826342711010006213884897695475,1654200044841279891914760324151645738055309576206078457228538746956214109835814920965366847220,359576863403677153798818078271645521653,38944752108731538506212998047078134,329669314529129426576726971729453684471,1595404420867097256681728889255074673556724579534214908,271180036964486970131641859677476361983,89399793408,343611846874858987872655140025574594308,127896290850328990840797790047608554246517157205765,285803329829580036327895253007712360199,32454083870705731396463146419361545,40242836263157024138059985339193098,14485701096053457702839214039574165072933536677563711012572579176697266347769957094785375918987019,502436307600326826814611647486422067655553957489503370950006527665005477412912338023705009331416448789255348727944972,19180029382980763326010922409612572752151484173,33103031856013376667005101714085646,1644360053834124854685791491456983064057617,102284826386,265863855375867962913309200400767260435,1617090934604280949211939098245918508554008,348928596598719402675954264545849153306,6670228798411354295501745248249089763760267745608138331931,36348613582981044431769426878961436,36348603698803543136440712900679455,11062487347334487942603347811156493484757686048,26611551472500808888218682208196386,2204199759058793745077048702482103757516549727399032921638910471191162188203915788196203566887,666178500078630095422868840398970562025147668923097017123690294975231970598211456840455724414746684549028696939403049,38944762012252443229207136328718122,40242836246231324793692236832839469,5498034083021036369793688235728497414161477308562448781015397094186729161921160945348976786650420809045424721578380334897,2357306247030429951114795390772,2357312293725581489278889858871,40288013329350044784440,2941563158437869562961677031227,120974352219143707451026935364485289789,44715231907040337172288,2991094064390740015298436863811,3733735970368301969457898133317,1731607411941990366810911909269590572734202238864360778646683087408017948368121725286915086151,17201286002215812768202940979910474,163707095725272496357966734084392388259893162186572,191416620472205065992626208716276012877,190364379786527528689797573576860951731489330009934,38483200953186117623094899402524482504785906979424952415051785099730454209635692989851728368366052400857899702099,142244109452965616149556444025493100373,38944762048520955687397951949018966,676051998630091190945055923173863202913147363059401298710832303142788093925590978498801856925999842532381503241951063,571200807860552498509902939729612721458791250246504676190230811166686278190710041614250385539809425856344,571203542291093472783546237877092991658381000854642019109119607309095423399694046745006967737455753664347,45600675622578395649888,34401264517302919443476703504209761,42269215117471162128203851665413986,43893669991815062738214028346070883,341258444614200906684619427034428554374291904668997476,3723878398533656491556548155237,36348603679460730148707435671459686,271180037251692689122488069902327093095,4753999269073784573876480513896,3248480404210434936088977512298,180786690887019920234345788377034659692,5457334271141015433560646037674464200149321034627077610491875579504271862041892314357052074986342113642238801860664334192,40242826342711010456573848172533619,181246186838042025835265389590622608872914285926260,289791500822561956476607513468725761909,204715715834702797636837746145348458360,1640406255625311152248263376412483889187318956702504826,47371563053654512605053,3773350051625434138254670108543,26044713632156326664020482336888706,213350911039757357404988684168257968007,2941454345225658593522458630025,117293223019939310667490138593108784160215018870666,114098476945,30505942510100884899528681235126162,39025881766491910105069208336799637,30505942510100884899528680966231960,36429733337224496290803960713222042,30505942510100884899528680966625179,348932491296809660466281005539713423261,4437085405367838472087873820574,14767376979867085314798589668497312,33103031852386599208192030580414370,150928811565337321715088955080439616865029071140492560751971342960479240152394536871713150126369380259,25962722379003040868005932969007014,169496124003323445779546238960107165607,38944762048520955777487551446161320,281815158925743098524559968990955739050,2439304196318859233643198233179238165649326,27259962838978255784270707921471199471277035763517329456882524061511759055647991240626,36348613619248819002176310619412404,571200807693592940399826902302452290695201921857403935608606009375665234121890858197881848013054623717301,2341312180296284739086411122333524329666486,330042799611146500409759671,3179084428597937832759425865656,14117795170470465304391943615158201,2703769857682865580741826779067,12177252340817508617384373940791677836912236477,15577920661409089415911617509562303,15578613939272752863787444742395840,25962722379003040958084526076073924,1677031144117637725396971433747280679770053,278644593414998471914519520552975559707385354088565589406387468337572923709391,25111423198109535113332885581654124277511383157483258131879890,338973910638288843288642360448372381651,330047521977629370054973397,2248356640289046589891889731545,4437068485128946540528741947354,3763488853013203693685460867035,4199311454657918706149969074140,4912455596463820780448492328925,3169281252668854067275066939358,3248457433439234608620227500000,3723874771756449818464516478947,40242826342711010330433475649771492,30830530399284352705286530546440165,2069001871613459173593639282677774916884454,24015571384941308276095706829723623,16714508171728172569941815892154344,25962722379003040994113323095037929,141578684861917544822378289598755248107,10293792989371134545197907910363423681370676823400391278015607208718191442201543943582620316308422464127473644,1592550110132024382740481360176909799977499658362656751,522114914739562733821054895905060531384315905743467481366448409293907118605674594297349484569024094938027557885417456,105258708695825956097131514980273238888610954925605628286408690,29202631731203984855190169828294718377919442602569468978134336471250663340853199738867,24831626723696094445621380537941800837974027214702155055317758549338128699141480617972,2060145019929749903983484868597,2024940592534156354186869310609205731059480519783255794729626929837118120680867204934249060342,5278679097571677947133996210167,1617136797513395282441248437478981676144632,181448059778641439907432735099429427193,4415972265571236923769334239126186433024464890,10073617122236321381088107803561398925887608554980763693679738812629326650374534499342558497439383414007502843,13144250228509732085025277803941118475626628276869793126396,14604483842678171126063670352779263]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 146655016892623630356021502795152878058806627183576061607157238269953957500561826892353138602933921148510029596181894880468975794242206216937636496765344514118539608843635397518556563659343154898084674745568507767351406263988324424639248840891164486226918764040595896177240820899297197444725760189895700121884899576819749215196536822508515267394960686475585385266090534438920943906446517184179011433570948584509729121873518070682097110038183965717446797759019720308300607875409602259249191114597382905778169003345015035737767027767590795826768382691321854835438281489070751722455583040736571596614174409956622063415890425743444724873360939744486689068343419094074286321962063218423648726579974133972510808697947618165930575072640650524787515023408856412658416075463569303155546073470261989107160656969812426852025634987340809328265633353508981000250216320721462479619860840887393936523790326632775860458315438727186385769692397417492553338942168380347640566574078175365850293247423687372739906541824036649413164623337772872050167703512619739104790425282777842162714031484715175275241814653691059115768081888804962305711233163133788967292662905595014334569230500196763470871280357218386390186301124092794338324966914162068797923818829941582984146086937641031849306231336212507829239064610254272253767711484928873342865621239367601045752915161927502748790387338525782066040898554814847978111566213951356801252648111584488102321950730480983766296342577784441614458396920806235250835684123627814235359726667224504375768283531607736131130870638608557284393772201451382750754663456218073837408097041323254516055091037872476930499602468986276752689544935506491114568297283540082150754708242011485549547029563704191873842468725538143199155285433789937614980149466125796637300984418488597812370596652299381801685309667199625344618392251743447554668799164739508086995054783257140823871522956600630360397391562513553593411247972402836371282836760978753800773061988462009204028296359305946819173132523529536117293124050965710233722884889226189071692891132003356338461637736454273975812931379183718769233286922123667194505681315047332931540787753227469909540725998450277283258777365457044298714645939090450475674723542558149275092153881869804435184821787606459819979214942421608787059440448526103760026764079105467288378077483071977197158129628396404453783326093369387455068211443792861218619933801217862633046515655055703034882156835516057469154317798527761354211991131864309776986996101125008551821342484139180893998897321662360143418391811292977648005558708483822676082735153050814162004876470024189833630567758287067230187871444450251036755464853998112401848660125614655710662990800153065146392260476225042266520095490536211200999302007168551665851884016898681168961184441316845103941625050772655674862223862213186442468698597177454527543428078461971554120068311485683546056298748838486491988158011060935804241220124907437016043164378884482546120573243207391566519677748255211728599665099264010733543429907883298483664152493100207701800894975873593568489533791377367360245154451117025668429072248653469438257140264997251244784668488441241806805516164499885412510833201245508784764634682599719690727181922097654921437715928589736282119163054265231704666216077595660077274474166966442666127865478792630644135997318161157396833914588594825185700734701894523107739313994907259759659374100244899171780543590359054352405223020465705041194861518627796653030712904312162251920796800259370477262041403593238832206804257156153030644402477293240660147663630590321354207165128350848521209010074802491113555580886881688795852671337741581387667495322384391765537199008830860412426016026857216501343649569306821780370813672026375520997281812177104243437677023901519051548941084293988635560032271802783450197665277870403044020311073513750563669455385350927488585852936629859388503138700057737440741742681481819045163474808011268796270963611386673423979056081452002903907045387004361429853610478529071937327603826400610195568791510719797148722328238700108697119998657080902593586987237123341248609883323217564033617367824029746914716082589716179993905609123880336418451926852509107344)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [28337225423931683936257,9456006026617632002532508992797327201161811972,204715715834671364975213941032007899141,220665883629064880959728941110247462919,37484418636612759533123763828103177,220660610093621954070521570096199374858,350926333013140101358080030046031255563,298432375498538237910987583213830313998,329669314529122175530566471374318508047,38944762031595994212804151236106256,170161873746808514122800793972367628307,170161873746808509400434311102721366039,26611719850481367213785215750379544,38944762048520955651366955906537498,36663613475681846271812945831373013539505639246025000904132392460279191582,2535573241235889011043306936352,36429743257668148554839500790962210,140912772126152476445967750501308438564,21294430418506025786934206514259845263562551551954648928950309,140912934385429305659331146477365237800,19982779980898989064813235871303463524044806192,4697656366355727248912950980012211731059185243983635900167625135182724051957485729018743806859397614528469041,271179956122050645967460099145922779188,5538029579831121243535229650871066203831467251538272700661452539679424792089616153864577149769501092176552651926655834168,1654200044841279891914760324151648148511421814521288679673834728227663131955556591301904406585,30506011840787713996916020431525947,329669233399483760923632574006180616255,696981374021346674534600306441713573304385,10397353766925818404197677015662845397486869964114247489602,38944762048520955687292396951738435,341258444614200913996833975057638725687079334980982852,2874788522477691342063081152862347763980357,160190229572327537729047108323625932872,140911798570491501165787385638741743690,140913745681813451726148126357649233996,680645160573946205408298928809460843681869,8762912169371864912962428359252047,36429743257668148644911480451045458,1263277701442455108068966326880870704355411,3763488853012987520906568308821,30830500683885788242392149883525206,12947516102489722038195878557497791462689294171859293902935,43243335325048703648575686997055582,30505942510100884899464909291296863,37484279964356260222626800415053921,1069699889406013868998261839972,343615579006593158382684746884321712229,2619110863585043060589382517459167066101864,204621648596380969407033901228490127378125044127850,297767842590622960051455434775854487659,83086567264701361609020360454845110386,319700023431096891877448496178315827316,526621118983038332557790622009090400477804920790271078684208470134,36429733317878731373643538887612537,26861702229149930002554,169496124072596100183526168575541024893,18823977806930198898093036393470079,36347989618887069809970804823988354,14604573000963122890918333606107273,1077386947648619239545115934252703289970636555973217894049499211620453940062114712916383029933579230615693,30506011845625926320794541882087566,250567915559458273633900463311363872916,3169277634155644667994081368215,4040897443360881755720910543001,41657524960963959850114272443703956408225908234394,14318020388172696730525442357800960131483146399,3831672420585703273945420019742591548696688969573855614466540440085778290398533810,169496124003323447108306287448609429737,230707273439838417453796078428943624211293005751124994287371478679472551598366,26611551471291883068604057329113375,3288099321908715335158465960225,1039013190695334286052432190714172402898247608983184339586768436718027565171623791791431588180,36429733337223905994916610151192918,265864829109788672645582608886605027676,30830500683885788242436133570353501,354246563187936337726579457820912327007,3248480403915251002112605722976,2177945404801116462586411520497713007827298,356905019179506169472387071941473016164,571203542291073085512060591585957601223555206030799861838873982999872410016659251487268009873705919420773,30830530399282434243902862874024295,24015403004543045903271312713062760,26937228762215408602984871358765418,36348613582981044305651044321106283,27423036036831769076487460338375021,196739780002063761798353350045605304687,24015571418791378817272311907096944,285804709439495551859429021114890131826,22068687851214777970012095779477876,287048352732343023360646951250426884519117802234958166924332564852200510342881325389213822420748293105592370332037085382848911740,26611719850481367339888204340009342,30506011840787713978870835596466559,3248480404210452950499029424513,34401264523347696187571032771697026,4437086614293820216304707606917,26936753373896624423361110571653511,27586176753566502289896292148353418,180786690857339584946068513693184006539,26936109630568790988305223232166286,22068687848796336359231651895089551,3288235932887478994295941634448,25963197756447100751516811624716691,265863855385767855564563582384811284884,1383005126336948828372125906501576659367258981229042069,38944762048520955651369154661357975,1287211732447286754534100815122849225521768033678694809,1484751216127785373920747068845963134423286490103028124,43486684641930401233451228752943519,13070103765463135331502226614322835946057890073998031690145,181244045019147552061730814147784443644002267830694,43486654931369753568258608082688423,882097313323965045829750579391863193545729180823929249751001799082,26611719851690145459447255248673195,4277165381546461212764443792227850835355747804093498359121598536958858661892745137097685510573159336968783860617925728684,32453915510861569230414072198470062,27098388731365070221992709853747631,18724300369960718832144142921040683332030279400286145785015077677637621965388270264347331058047409,289791501060241607873256039778228804019,289791500535351403258168309819045747125,26611551471292030678585439728966070,227315350220280950139801021908056316344,200727545634010967032489831789606672826,121319354978374359577964099074269142554329829448124,22068856289640299525054743957772733,47488005385650867466456787960239077797790600794204690961947511642007017920,875470296023690603337077613609163003635685504832145675377007270340,5268819102129108300886286178757,927979741990263327605484862375723093219609076123769286,2475452164204413923332926265994893805581051150331087386436957831620513980641122763,999835197395485626674233923515857611713741403409652175,271180767448148981525418415401665829329,285804709508816567281951479211538979282,38332637331403948587442769427904277426848859407365514089305585149266101760582316133938796785713043862191742228948,271180767418438420582623332003373390293,44785759246319752282234510054463958,180786690857339584946068480707029899735,297767842768886324823052404841415875032,36348613544294089822331009730648538,522114914739562733821054895905060834941157131411063654396903098520066174575141157092770426502386516425960398604311003,329669314529122175530890734953051888092,127615299703113955308007149046949091805,26936258217225494326579274665302495,12775265998220678804257770508992953493184820728499219536353,343615579333458902830439810956124035554,199442100229240112561287291381644763829580873502884751235662961278417917306507126936541668,354245508532341465924518042068999903717,5239543750348186795611487574504,8825953875137555596630528070518782322363034000546512199657057947831911058526673791220568122056818878060796405,43893491649858896056794197190449654,26611551472499923282298785941789176,252563705030939839641123597313348868601,204725208656144503578353730993202534906,23774211483867984588215124096096228564260723199]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1927722455180212102082973967675685346726893399663997531614715828675123014874817628526290423114314219899201277655803324663888027123319258233441010794784828096581970482859480881822370941618040411323574706408935986315451738505298586405316423915674381452874781523071740551412322298538137302261448527539440030331162352597714794860066786408794590850515563378570705445867202345763968888211082681558072032150073839826887555709061049583740292142961638716904820230935363919719890850265775470433518935298479599834606604535170318502946716252978529700888238911098517014255663132108284389452786529200742895612206910748522586261856945060462797234560227997535420141539068103864855391259947144734129755883733419053272338210438281890310582887189985641756539140941310930462817528497043009436820660675825218979415667707329479732576008325593147567297029722853543183934266598823299940612522665596244563391582128216163273988029716614787309367869347704123373869514720675962348092843528148814221619362310774213126021624659024150183302594874768111225904558315612931666634867535304242436299378597487936194784389829046257789918760892777553650977396636258620973644773897894763804575874875666103599101657507730714345347975451280099044264489442575090598684276773863983635968410875242245019022158366454411435774976379851380229870715012567713082290008516133310326799725637945229263354985350253068235674948840894409571681516844864854081905507223249861853121658454014050977608636725518416329022529467865087604384032915033893831056093845260760629710322595956090614265132843803655458654011893009504133397028944466246319497860867744264869658672055204443743051038066339524741662740788511962307341009235269334281595988189792278553809798752203433385573593040628331095078855777864673977591017258105614082074512657326268359476488429455638825182698882971034516998584360022378256980625109425156708412847838299447794600574482343454306186687975846375447002962192588591616599247472219658710411061970741770626938161986382741166319690441657938117399707752647783859702288281018646344783130996972107112117029529060742503378878189328756805531989359609228500594524258992101086988394690246247205824749760285692251065890070906697758716763884391857686848258909608150405508525503932040511018628607430459915474821089243354835012834388885990460971627674899031220042838016381498939588157696224204739620672682696868105152373341724375257979462584133972622703500052753291852019765052224292638830625705397927179319516554513512048538279511727702327539176492850113525803184853949037088447958204740549993300977278417463362827760320902944990390788765460586599687460068883302789403182631957862549918259443862659117363221423103833252709643854479007090780137177789206016953106877311287075910326342103858452482444486452704445895795471396116526739509701145549747932601498281094664504199811471147390736622785041673021116321556120119158183326459154723918741578853021443941600696595255821565590131770111663605609934796244313562163289263251707801901001301242739326294501309066502365326390294062846010332441643861720929554705010147326133090069739736074616573603163126593752242013006544068936500169281379849042688954452002216456219150326922000443245085493880321105390314068699081483687269759284366367287282355751957145118524603904686044782883505165514918929267972158520989726845924116673475619422463315907624491820840292652543004402022249407198919155172624182169582704870983599122430623495678234193654235729283047132378402561453762461502975221194596205207438)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1617102234340319338048417453075198885599744,10147103151055164270627095601502028094996376234601916552007623838842175534676292135715993012064229932820175367,180786690887019920381739585985157634568,3268310416200443119517873314314,2941563157109253651680742480397,180786690857339584503274565343962733070,121319355060043456867103957465123348651404796467739,2177973983284185192088931761632634967268066,12132972043740226352335666283631421527484013285,358912249306743442924412544058480040713,24503042583965442486148619364932396,1617102234340368855650580028787683085097777,2177973983284185192088931905767614252424011,1210126202607564536792047271996946871927935843562361357132403949871381358177872824584714165208,43242859934308968200162970861476826,1005726599432587718034040730515784997627685815159872238061293716068596289636663945591888853362423690796011,5376877845530853749975144928662366584854505215381980999917283269135190883514383808898627076802781522482146627965243464703]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 11696411059849210632132542536131038212001661213423799986421080526245210218382388183181295457199158018318588280104077156817940943444041064964535401200740243067456464651908956036454966959601505849696050273783776666194868316643594234089993708083244169780077511485668707704949731015684008086764151904978742612681236074066023351093088895506543962262282270434879116050356753679702466705034097742498410266058687445569735341264713756134383181464752658484599328030825121872050011106219195280707765256108365340010244275656160630514130185184057763033198717830987085743203944203798818578286692122113138961132950887161738413283275228557543278128649164942830776415043727487108689300637296335338797806844064835427098353952907726319226155149986673173048302099124249073977199881159228246148241212980657977186154124106374908978372189249485631267369612487804225469260763782948912785445274577645148097931104220019096857765515749243492351437830271084277136519937200139961768911267908499337320163903032807594569974026098318952321716939315698334301250197564752431854451416682036179502311679364647387546611576549074261912950473095622526433115693743447401823207993671614046598323917955437299214813736232178307699860555176882994826283404767492128044157117739634462997114241427979933560563668632441459938020333846915265176864963108621677027442558621776236279743509842135117597600331504060730171409946182836420962613979638265175717234268237393203153998561884539912671568002586571952632742352256686397023675044619060454209902950637472123281533478470790898257616790273833072164893401964393297371974403162682442250230861356007186635941761538361563633365905378246596450883405841845761836912970041581411537871881063983388754024320011562372841454363194990995665998726107698685594001129552828304095508296661132167341917695216270676911838185223900292466432816735771081602732314606127717475602900252695423469733964991719677443537245981003459336373557970072918974984116509501385419931271379038622835020424165221980115267422487763080632385616974024591429437306222979090027932863748399129051914670304923281000338899355785903802736088982084961940795292305456014510884080600231439178435092461369229251581044835865794593999434749920168980579169988001642184144358939638504540714780121774562077135988650957260195831971561169461012733709562883245868358512731946977666775536539358967241488558702912083976142205747553519158104381701154495377425879122988857558789535093360514550872700196492369606409155619900340697538636248392814952061415737233350772985134824428790670874330592367764396397905864939821535942727585062628719253235457533655592952105183990106181425166072183917081456398301877642727138455687345730249311422814946899976213153107539902085650414809139378837768647064696579867098976713669824153673627186862984475972092593881636237349652050557807601514454981905)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [36348465030176330060011458282429519,147720483716743717870122958007439803702140605903608564103076654037033857199416577540332879,147720483716743717870122939905081426504372659529839110346259045227088903715275177042484604,26936109645076196025629157068283269,401546504414265233750728806486720291108759901489477426010223287691,329669233399483760923632573989000748436,3248500954916242623680628399517,9913353851761168685400450037370282360207940213706276798108093169081268668867933011512727695367619,147720483716743717870122939905081426504372659529839110346259045227087722799375494982770117,665273915421716429789597587096677196552793671521745465590592195407050218081144995889879430281667673169401,1625079104741093669292868253526692615300074976261804232950605630722019435852997156986826156091641950702346290610413891052291211946666197866618367]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 89847079294819552418654145586002460856542505664292035480847750130680942676550367004209092400503039490621626427335268966245239549091476277765038057757891346802548497738290222468781507878381805311789924482102366950591778617366982342859044753545342508942698630717502849197345869904321875962585586131190932957396536029559844677609418681168566201026143008380668868233830504826463973487410000623095285004033132952624918106916300441004151187209698676575881176006614035088528346151410268756774256550913216355052669302675377561297336448708605016978113439440795740896551232850400874042956935028905701276435258906767063884602661957147174930160112205095699048074486024969729402560218635523662551331315736890793765513758448985611019033441737883391690862041198900736278073192166755730667755254761222793605139805672571180479141718203498093808552000826732104965634855523296324436299956381627442896524711550567704465929819789130274094922605617591307563868896186343208231098005386136075702175083501207189136967330295102928348414838580225755425150187556328140145544258989490316301614564772594833535810215179663807095608770813238766829974850830488587624575173979764583449503412001201358032189226006096636042662280709989036125911693999421688827263364332057718326566401058506015421296067849533092371578368193331390788930901171517787159535683133360848064439184426497849679195607163559182196056273740838921696278842918849835118104676857401034414544670917833173870497636583703538159488285419258334009078026931226700656140444219707392454354750645579648546529899740452149658784798503441354689614082642920058946561453738050025647717750601499160542391521753655929157345589188917082419360433200361533887158332648699338078594212700061181375011598908218489043765361557958846349439028359182660877637143349875247039723153302322415199669629668449709283206418412107453056027334433274310854937385936220882071073294120858538913653292461192487426017521160628712479127864780496902225551682064260871975137702716329990539959594732658964872526637273342585605904439821330861226931555319440960536885640429853914614709686449339436059177838712333252824683988685006073141616806283965006987205442017041925382968337529279572929155746282957693798950749695334110006371404692500469918362870779283330637095117099560403508211473782381042835120948153561394814729550254331556333733493980379188540228435608114552559119423787460272032133678035307853507692003835824192493134437410103131229209383384358382249326998494749439806331959737909184840028079318070192169020842872509907350454507878672117221531005142147115187561899336918963248393035294198723581762144749681355835556561532761495580089236461227156674760593184086851320762108428535132180024330466146910966802068090510806874993257138313210393929516591016621923182354818838039404)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [30506011840787566422932642013617789,30505982130226771093715440998555263,298433754543887803641989694055389634178,353595011656118440685056017081438379651,5659251085311481777740849666278021512175532260866001170163371566473106901299580212742668453052989094594812620583458676359,10293792989371134545197907910363423681370676823400391278021593519424698820554506236657426211556933163823505032,348267877170094058631378020885573541514,571203542291081249072986258221022827847342842302904132587055283723069018969741642924058289888111118884491,69726994908579254037229767849245950664958843054553727122443271938851198574989393306991616951071121037,571203542291081249072986258221022827847342842302904132587055283723063701814329970308712038559818685980302,69726994908579254037229767849245950664958843054553727122443271938850955215789546575795972467362733711,69726994908579254037229767849245950664958843054553725294584970697116633460815017378692661897781681808,571203542291081249072986258221022827847342842302904132587055283723075001063649955824802843196268883320465,45397310339271097166240286878232494481303454049517780234712056286309115122782224637134081936353141200652077211282,8511596058176178471341524395659906087031108771307827794749141930719290177115052398688169996951187,69726994908579254037229767849245950664958843054553727122443271938851928820968123427391532931389431444,69726994908579254037229767849245950664958843054553727122443271938851117465162855475038471226659020437,1039013190695334286052432177204578379764539644935037572601213614569940388777723768038506995350,571203542291081249072986258221022827847342842302904132587055283723075001144759782362635120640754253405847,69726994908579254037229767849245950664958843054553727122443271938851117445350977076960413878338035352,69726994908579254037229767849245950664958843054553727122443271938850306109346705123913214048325443225,69726994908579254037229767849245950664958843054553725294584970696452425111114630852011477659870666395,69726994908579254037229767849245950664958843054553727122443271938851198574989393306991616953487040156,69726994908579254037229767849245950664958843054553727122443271938851117445350978405162015985129070237,571203542291081249072986258221022827847342842302904132587055283723069018726313096672396162416866031148702,2384766726542408382345033034320378945741618026901233939925155311471797849409795204089156785530592677065739763677951520221125991833247,69726994908579254037229767849245950664958843054553727122443271938851928741735124471978989268611735200,8511596058176178471341524395659906087031108771307827794749141931530507325843721615841407189229217,8511596058176178471341524395659906087031108771307827794749141930719230753574724513173987173441186,571203542291081249072986258221022827847342842302904132587055283723069018969741642922730088286006206897827,394058394784780722542747390162312961553692295779530733606759949792272606919923098153856893084643954903059919982927524,69726994908579254037229767849245950664958843054553726757067862606125469043880061902487262721202036389,69726994908579254037229767849245950664958843054553726026317043940674009951941165858628795092428758694,571203542291081249072986258221022827847342842302904132587055283723069018888612004509451608192322113740455,160033171213465309508128416071822200202888508048425449404866125834421044006943979534290963421527316537014842738897913749575954723652723908264,95714558099767467838023178846665711275,2373971976685786453786828064611498833911485,127330231023942466646058713928950225129379351654773898468230124668128723422642115418005220,25962682697221200165817739172126438,8511596058176178471341524395659906087031108771307827794749141931530586558842677226563247464881896,220660528963983539463371422983892344554,571203542291081249072986258221022827847342842302904132588517766614978027805403936131391658881087915007723,7553053985371306307080969106229152719516152734516737318638,194748527886597060954438363504550474099199276326642,38944762031595994302880543442181875,40242836246231324793729620228185844,2341300877963929563554585058928310311395061,1862167349004541543545250133639974347382528,8511596058176178471341524395659906089642530218787652556513847324929614195417074220594479524585363,2923872924840597328651607569360796778831764,314022468287942000287655205902938135715043275288404314092887546633116972613029397943945799929924638999831880130469784,69726994908579254037229767849245950664958843054553726757067862606125469043880061902649412101681029019,26937109998552848463048909389995932,1039013190695334286052432177204578380083316677098102118715069253531434954309590461610880770000,329669314667782341148691582941773864957,1039013190695334286052432177214451809382473249195222782744640202780064111309173074171716018175]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2061918146373910417927178488792841725589186489699807597794616080064408469259191898195186535045128677143494991786424711628662450779202304685736455011589413247243148006633743206887306832886763630235377161142204730062210365168988102539931802189010553541168299252777013199818031136497028144845003600145492377793707679128728594474754514030164221844851554777593200251991124907287896330745995463564727720869580903248010601927675780952694994015757685736678185057293580573683224531863445163390680237315228911445246574631013347071217547357664027811340845844899886276416701147665273857543177937053664436542966291797176449600470804070891892327570129141350435178029990621383190627261588022382270973308709349469328477788520108190202323775559021893946844483681281139002868464076833939154420021024248816960133740702783028629560581640321503863905844590684237418909493667006941642974895871825580804593127786559125970687745270777331756100592294471790106713067997707630680502658858092883073889176174773753272227590733803208401607121310382523583188072894705438608369184735419028933756192409104859969387557796319971226722962834766067240456774369430178440181083783884334601312193941559736453666640661152981554598659384180413238340442534080661459361187939962382915697876951021732849475164392594954453722707312743453467881495399389279808492085476101570313884358367578117462457372451505749763687065244081736788062488252540211680752683953062985678462046112728397196000956499505857864160918853325541207065283936499477906073165730040036329671209243791815776580997210409788858921678653165668799314415650473401287170102565059480515549754857570873329205077522810566228357652794436807778754161766939932793704320018403419008960833165818339331747734739866565919150407629023032792748272478023476416780794429216902164168845248787059684756188501036792721699974705240973503225899079141668469881170115436455898059565583778775025853776785312045231440794546332387756208200656521722118701054933725670521466936762449986895577717112900820693534325672280642286741337271042124089680565034895509640927786151266613585896067836390336526289859373538133681224123461430570819789885413856705189362671416074496944690612161803337649242271288570224109942105949030101549814017639008705134924234709208407043321304165761531621657201536470140549318473692293037268060121431734381991604824444143417410686237285874527080526949879192641145239774269054600173747304450649955795755580995097821135560813389314886781370627620628916400151823501684346096636582275416774605222540509169186979063888857002796407704713950293636900072914070012105588483644917322901453926580622912558264710795303024347726168065790923222373908852836820266269284072423002336654036643460693865880797778666473277366826385382888646130136259857037523932464833775585247533203205646308425532056761428406881999458612632026729866370425463907936774770977912178657785099850882275711965067611603982066763223458318641474249856775348223285299938516056994746596082745390852417927918439688251645201)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [40242826342711010330503844394737664,149835186202945815753065736514208022771981765746445382133736645082293663942075724028549154688546742273,5659260935813030876362566146509124292854801282778264696544413677041295207487988600460388903675660576258414207277272768522,126832664879801548590384787256418259287514242809826918788460602237723993193773558516523082,30506011845625926518957323532902476,4753998062509238268276360880207,271180036964486971459933571157525798992,36348613582981044359694239849685076,172635677632756224304678617840289976783502936096864682068915306249935367359035088334345494375467459674933710552299508902484090968,5376638963953921841557338118790298754611331651697978184190651787942326790449725913952388342901312737372415470504444534875,316837685105069410967170448840872529212263676215325015049125308634918368750431246311344984438350482176315192421275086585539436636,20027463154350233555297480116223740588742451294,45370423380894897594217983985317438495307718133435047642679646281000407868486480190721254579525328496390213919188702566916191,10073617122236321381088107803628095169288302683544740581044743047552810161541943464229286065827941376680108129,303958742797622621297663775448848827557641121681945425006833896363116352282608134836765570868567658992758061686700182559214641270,60127369418428579171563122112185052442877480570121615207737947048738846323726452815681687737697266925373401178260,122767958524504720433878052542634419952678619744783421977512225848701664266352471332688074895849005226,223313615651031288029907780071814659310578425781068314816005692890395266005360319291040226,74375036238680581607136417246394786328097403180588010491032714465263331487924485554660959957280727523,413046353527251939647090636731219668225838017463253978454541050358,23418227116108110272189457388782311002565878270,67495059425363582156542361530789279057358856614325552276530560054945853444165881789830942758875088645388851323391]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 16941811008169393073427939727033934022687564058791242689519763907376061400057472708085469694436700945659885839817543596676535502550211161138483900624210948969932983834236702286830631607447959102328106191510368496754122692766738048694099050639945066445727365855672457565113465038757195309191112454476044380123700343104508302583332742597642723376168612397554867120150207323791631463042201634895559509478231992536818704898456087606172696454821625517542534789044373167216689687761036834708366463416971873756338609692265440567298792272681333880926600836486025680596508208005538426212794355190993184981105078598420362511281657455521363001237354429551845105707078733429491702404358379383048731148753076233265690806361697540493118091521936145562889844911109621967216178681777731220163269539057947276697933626005424159945915464474457446091167670101687102003614125104024296232495351154864396442464689886513744009814072202219012513268105922040169365712575208028568840027445219639571963654362066748637250764097892946235470763948372677561466876933785082913800019797802283231794898334815878772155592775577940380535319427385515010029339929027846229979901467257102228286748143533081778010051351688862459302460954131575434087185150900644126582438466510491099818628269197912579294136578281089882418704229929544156749075125141311890329335392351119178062516850566980057507515197135220431976395689254892666782539876692148649615332909250196330389864140022420449224656326203635180713877788241363268426752674940188624165969460207619865216386996829210008269935505053394694284801326553183368357658263214097024072362951243577922519949965927177956956570569542673452630434586879917802354567885003565174642389190500664285459710136959799414240300791249555149706644877334315633117663974255399392649149530063581576949882842157062299925965645252868541693399572793171849180588219905496742093847903572599474077046886225552281677061115106925725962521786208581416475035343104055828095640915989443515365312806838412257390973193029856534080608804110142950233742190996790774484402349660686713187178933756162246108185953998080419603310555816961544911503555361287252282330836913120366096575092251925343720348175136848335406238669066056772618175510234167353029246291589804551598413596277469309913288687759859033237796403740031575814398979097148440277140599934113335987735886847398211982501846052843094182631661071680638768731885504434422316213207198837011000931255821750452635724911621749058809900356438671249971967651889949579464582365057519319181823840700549172858204438265203340375897107248462363325455511459713749030556405856573837905698462526688893680908601440520052952590297167572458240452207122977116974894971975366284350538360300760404443399719056176513441289071685322367848803715532726683470218555165007767507192988051620182726347683777084960941450956845801444287648520490)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [69726994908579254037229767849245950664958843054553727122443271938851198574989391683515997882928964344,340180566606693623765999504875942967609410745248067756289029743061437879821215,1595389806252153703421801825166832420255186735115379645,271180767418438420582497224612979155902,27259962848026280209685185745043724877885985650761226000635933803082027141757881394115,571203542291081249072986258221022827847342842302904132587055283723069019537649111824976734033749980849092,26611551472500956390102677898503110,696981374021534847465200782327642183869384,69726661095409294482400744909967320636567225396195389414730010415974592988462281697053927837356106697,24345959500639662177891515061235921111313425504939120175004805446903402627840178496458,1782773906576925186282236257227,1069691426925276478632840242124,895967623866030263477014334681407067165318324301276064921340517224283071994974404169824280781592803255245,609280296867271324525661530082466089599773926855376981942539996915773425888943497477971928109020480644046,9078983915854563184464894683397801065441577536692872374393641902497965269522032018150984043832271,895967623866030263477014334681407067286646312228244771328026765525278259497495960588609798611028771185616,74375036238680581607136417246394786328097403180588010491032714466592884279568884865627704522887504849,74375036238680581607136417246394786328097403180588010491032714466592884279568884865717796309328569298,74375036238680581607136417246394786328097403180588010491032714466592884279568884865627719918734648275,3763492480380742175149576856532,1747805223165612392653747998189517231203285,9078983915854563184464894683397801065441577536692872374393641902497965293701138616177535649686486,3169272790188116745079097402327,4991224191936686690514219254435562206001348008799248236073287654734015904882468649006599898129444578319770584,7339766774710519918403701429710089409531009855566707660714449325579139904600430371284511748975537646731371481,7339766774710519918403701429710089409531009855566707709766279254700598128773459826244017415272210955998700506,4991224191936686690514219254435562206001348008799248236073287654734015904882468649000553940793740531320595419,4991224191936686690514219254435562206001348008799248236073287654734015904882468649006599898129448977440023516,74375036238680581607136417246394786328097403180588010491032714465263331517639882938820446402618958813,895967623866030263477014334681407067286646312228244792280114238301102494865521722409243168398477707289566,7339766774710519918403701429710088504905434017021857931818379249868111641936244854408723747279154630449275871,895967623866030263477014327270713577008212795752044217252988345715920510122700872569618205033620400350176,609280296867271324525661530082466089599773926855376981942539996910328908018238208340274470408221710459873,609280296867271324525661530082466089599773926855376981942539996910328908018228304819222155460291799917538,609280296867271324525661530082466089599773926855376981942539996915773425888963320234636149179199822865379,895967623866030263477014327270713577008212795752044217252988345715920510122700872569618205033620400350180,4575734696852143495494330950629,3723869935315049426203943150566,4575717769086439512511479325671,7339766774710519918403701429895362180065020095429008734370522565053304343103556159090201789528441070622450664,30830500683885788242436133569864681,3248500958310695756813893379050,74375036238680581607136417246394786328097403180588010491032714465263331517639882938820461798466102251,109371047835208772397096476401538948643388438025317979635261873624765289670608716529551015577772991468,74375036238680581607136417246394786328097403180588010491032714465263331517639882938820446402350523373,895967623866030263477014334681407398624382623584817032427578917601889094951432656706683146731328404300782,9078983915854563184464894683397810938870876693264969495057671473447213898679031762893131464418287,4991224191936686690514219254435562206001348008799248236073287654734015904882468649006599898129444578051335152,74375036238680581607136417246394786328097403180588010491032714465263331517639882200788545071558534129,4991224191936686690514219254435562206001348008799248236073287654734015904882468649000554973883470652213666802,40242836246231177039593454716756979,84326752191330156751736330182230926473514668303712170841773015506260850232913460552701327610174094627229791265780,573444380992426457156742646279551201718982574684716537374347017142564785086122171491093020274851487785973,2439304196887083626075834456930828261172214,33103031852387927499872723498968055,551688214137298088192498069133324158702632717569992949240984951425097562540603389089989828430970048936198064820036600,3479275619725248328994404160306048305324991481,84326752191330156751736330182230926473514668303712170841773021492571556740291813514994402416069343137929487295482,4679277017993646067803072439929710509079864754381238639032723029250661995704428111654227016420268551524426747,41657524977319447509379147341180510025884494832636,181244044937473800445998296173915076438564757054461,157130338433506683903088477199329891199830707315710,571200808060793133989786433537676307820146166996158753043192118306001728268842091345810089860208464602111]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 193409505882111087121579105614728330513212219784777292334474485710127140189908078730407923357050384788853731952174909008717394295922558862244933553688633859992228423776983990564168731890685891986592392654774044530330125816380933582147185059090801937519830557289663238190709654416462962750810116591890991269172773185286966691683933674535196422073534376918437953272193475469676224538336579134510652969760340124621482082613278019234918813723532787630967051785210543364370597043741867763069678750601775367312790828652555234539465287920923014788085408565230035006679392890840866687075298956838487433699827084960242163057623312325350608710348861346755948387016858943735328836345895872634379740037830355675484434946281639550020171298148492956855259634793267667246577732141930031197865733872718674539029585242430460866301985809545892696321868635808131371103552449596502027029449334364000200497651031676173779206374340193055373764430645954029256330795197765464723229834964882781241860193101278850905270019165441067969250381996671211060950967981769757827568809782707424381602236715488583571764208677400512051194940383379230326388210196477870603928324778130288310284867656046497415753244666923597704335118562801651070919739466771706299977746199383367425965643125527510290561492932793268001842153039990081577765858485221826783042664290869241438315611191240652691443067231745338595263727632509834288683596929722782302944752756196399248962120279333337676932037242122523984886625700615871094957488779845176230816929709259623950127461618352861287297400750364158879633476017537240314096853477454299071620742533891574808141131645742744934759525912170786098590249102545171208317570805737260347531662062484570117070863616497043953643628384616489154628941853725223671473544724311609892528053942002059150541730009243922662763369921383453877038315359718735657776354970936960817036456735842730406819856016027386886201144060927375895538228234653398551903651824964953657736642434277023928019607512431321094784329167050515184249071074767562524976627515463847685561868571553717365446965777988760558353789657614046853615283055466027486042672222926531309696857184452003100774544300220393227964854813320587552162603673681868733681162505109494834448031521965980621817381050246087233655105698379201265897199046461418202702266841556916410047418674298913682868907130634849753244945641400597572046816534008997834726168904390681822980838550602086109083540868242898829314150425735375320128394741998701934906873401706417440073623349434632238557220454627486658578328606235322209195385919310501728499322974716293926361173294687076443203134483009370272397891615913712043750337571191750971760859105666469561264661970449212035293945000117869249457363864153841763045166253388097275347879805354267074105427516095375735858329321911381060955840607553355400048496740385072830540887918496184962123230738456040568557425947137498913983482207591076400232551206086673184352477058199208101951173334523474451032678205295708567320964686826454341094517322744721846138649433609528415956917332498313)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [291109219548633835735477665322311883025099856799467033682269935459358929359205712461268384907646996234157214400294429622643303424,1414231471167538989503927237347655489810456052505515475508554188799470529405215443634958289923830759128530795941104358763495744971780,278644593414998471914519520552975559707385354088565589405501952551242929644550,8511596058176178471351476935138828132053760504826561660266215045903724744080423136419689814664199,5308433183386240469683058156552,571200807860552498511117233776283897932440262598309690683213308286585706615114724691576609740367350309897,22124517204281469781004442167215627727972869130,69726661140233536863987601750204627419451436351855434088799006599883594176842071874886422827001553931,21294430418506025786934206514259845258726553107556761010807820,13045140875029374798484305082774357634208591039483286791181,84326752168928334427884843655910957483369008653840153010950142333132218187627268532195453269125184345793896752142,546330414350060317990332125799216692402529003939438540164006257679,671146738650028853734447576124564937401081514288035292763985983782046727269494144139986901472854224640456263746036753,7339766774710519918403701429710089409531009855566707660711456170225886215423949224747108801351282296883356691,139213606577682076026877718164925830325994923631637,69726994908579254037229767849245950664958843054553727122443271938851198674029432595822355228460688406,25962752094399687247799226938991641,609280296867271324525661530082466089599773926855376981942539996910328908018238208339536438493694631453726,131516961423636768009825250372975904020548433552626417486433532325482746960068864569681598920819581985,30830530399283614961624373072929826,916125326545630500376352606854490617711574291862220851523471381896170927644871830501258000290191211865125,30831451430300949341311656860755026,1307903929471619868932932516746078202039674680551150840223553777502023615222797224603166024787,5659439476153608288844583375438500323829037804701988886532238713619613750636822266711856555002186546121561491144265802848,13070103765463135331502226938910752933639117512372444570799,213349531677479420857124119942004843701,5457512813586125559904371382805838925741037794727695005108169668239061983739992923018517599666918019892873470546597225655,719028062773864266147000920349963125256615532595619512484184388345152456910812573774269133121628307301593,719028062773864266147243791016771136428943942112551732978094286589966716785734161836357790246580539991264,131519164176568823462862994988624168464490421047479379135069790592221990819293374300236203739643487498,719027789233983730842976431569968525134890865562527499262364346021413117894179270676591092583956979229968,1113240908809296669176996288310604759307560183259564436933722225933364146324382949816864645582382052779285,592309658777674439737940675413500030926576226421762812982736915227847968081570839976805546262537307587446223954617627,21073691120975854949050660510552039446711656182534955430531148458451095533504531121254349666242900044064823925833588866655559,1307903929471619868932932880720170360863524683794446993319984080537547043842643944697965421923,87771946927976529643917993387490284594045050741359606976948102562849045351673877342509624147308553661,10714348990231509966298583177183872631109014983076123898553235175642038143631112470632132287505911,30506011840787566422932644429538808,26936109630568790988305232090539513,3179176317734370268460225963518,38945405777343745448524120385529343]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 44533488285601740259327190980182213017573403088516869831134052388362941979203033622760569553698450358701316818786020937669339694219356557868136047619714477568431365126263120990069176872845838155142938601980638810033574679907219958950168541394887794081863092200797707566122057524523745285329280722985083732382240455242501631283611183854504118943479811182979743855315313152875910015593338167574312302031603268235580690942255465959829720808604657843323522710960641262727044351694533884324226396342402661236850077305920862437381530574651016399293222210436346848061696939676443736584584331519993465678209148628619670803304834784752316085492814965596525977419160409012636010330823941095041702753068340925818744446478782068430482262682712459648790568195534820438277943165032206699326572647127650457401824183491765678319783669735553921339793891898924367687678798812479398284177081670640870494542250164588820397461875940820738206513737939804689168552794567307162660772162136228541844153525226142630815887635397385622274367841696653006106629701536617152735544809664145323262138309800052615893352165414194920084544437490451378440716587457149200856780614649537083833341213768837948491440798230221311431030357486483807496229548301922168336488954846618818662936232955406181921826901205653750132621776449424964556827537178473835519498577945179091240200320586892357885739294190110178497390627946797166580929048642793500360247208084640637607324763133991710278565239631052765253201531546178155103427826971119217242822824612641705050522646669960161166611649363702525609501545714006524558186718810014433602146882736338131463357761968922727680498578766033532189666029695367199895764055998089779933126077948618936441470488132371303093734470650366956880205851787294352018596584768889221807698940789476591230634881122637558832440723212243187910558790909603676541052286479712617311697606610185715968903292444255562176714527591277039144337103342291874656403225058835787039659280426356940111054007681069298871759861301997141810737524056799947567240755082036555511746547988287292843800356326964782838082610761487433085001982507826509285880717929875230397797089122381053161395924595514864525075014061990023093374314864192046856314752301369497916385073190809541528421887226026560912995720731033335807397040868411374968380289621018203739917524440963046818128214804912135364319504096440185746678413863031490521575711340468471115929315634257367930729637513155846229611996076577308473322772974276587801726066803309304497138647662063432634365699753317425729185639528931256788530448820080773981896944739554820892944749080612632774607097482721172009707873731505183563675073093924964749395328556828577571556858811448798615501189121184347437200767196391276186188160861450539207539670332939471081495223086437575592432113983747600403783345380343492474806397182087424725832185219849654279780661697265879508048993732684836567394213024849263097130690766396548440036600518350373162)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [19489287279123363926007338117749649251316358294552667915628684164126410000937047402202,951961515960315155367547862863271052299811483504869029133744396989194459507223126555176798399400511645406,573444380992426457156742535124574392479203970823194711304122277584822570337727693853956318932654830495455,70000534789114557758391422744919878402530773590285536714877790434642835186233562336054042129713964768,573444380992426457156742535126384085585303230972770403769258211874658870719102546571812374084328796301025,69726994908579254037311299052657280062723531124430369725067738091851315606491836451680655123408856802,60127387775379220591507731313565431516367783476695889708843765657457739642440530190100862581229964905272955741923,70000534789114557758391422744919851427773761954732758173330209790949836422943255903282450859548583652,70000534789114557758391422744036414415411236214621212089451207023220757655933235153935407207097149157,135618056532604915793123354304494629349535600446992734513998585028557119818789194444252507878287582950,70000534789114557758391422744698995544676463913534845985737344976471400935833803533517250084387006183,117573238053145067113493346183844598232002067160256963840808887218224689942302744242740018973935511272,70000534789114557758391422744919932322424710812090795670366175248224992043762663436019410298436953833,1039013190695334286053647086808938980963578845115837787600709876709854240280332247497577703146,126832664879801548590533081777851642772586833679889954900942363553402455255039477784094443,1039013190695334286053647005924160657593031346621181861039429177955811411373334641754322872044,8511596058176178471351476935111856666854708616589599560394917513776552720506823128879542764152557,9101565668214735122461531050050619036029486442891434381385525334300217453116104010160353968883277756249515758,8511596058176178471351476272530724109814426038414123826547618102261681553205610782985542359426799,8511596058176178471351476272530724109814426038414123826547618102261681553205610782985542359426800,8511596058176178471351476272530727401627230382313587962252567865105182464460884645470259913008881,7780118508980613669004334483550144401873961578511286740978746377993892727400757796300397621511931241789761266,70000534789114557758391422744588567608065132033921637513543591097950405288528546047032280683269695220,8511596058176482028216223202104694347283025343389373172207376152601404691948354316959993494087413,8544987156874335663866140471684132619671454252075356700750689007837290423995971668819350422398711,70000534789114557758391422744919851427771351425060737184936006138984763806570266581478096884046341880,8544987156874335663866140471711094211240217167477790558374383141499414905951421154648400941131513,70000534789114557758391422744257283783419184898564983270591628675032094754649526678685001655714424570,8511596058176178471351476272530724109814303432781620845656909275700809083999593469305756110137083,70000534789114557758391422744257283783419184898564983270591628675032094754649526678685001655714424572,5659072544369677468550955146058430461305095483531531571617298643825190565858086969677048652787665628874928478685438781181,69726994908579254037229767849245950664958843054553727122443271938851928840775164055957617329506985726,69726994908579254037229767849245950664958843054553727122443271938850468408243661551708449670403565411,42269779694300111129762071652247398,26694136973138362909997292354873222,163634827281856890419095189948138070585355202729123691061171501297614961103817645557393290,571203542291081249072986258221022827847342842302904132587055283723069018888612004508123280467437939697551,1340496505092971646313227647760627248231114804063061911997267087258986657791379818169619294107,405149979038075365954288649998127202402415729078547523302598123013557576072476497324638974088064174556278667325057023]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 809238262768519738719158620178962957157418904200850283299903264459688112754054313891524152273893142142872604306549114952275793542832048854124164635976009350660899624867381682855773859197773728665780982171510518700600440988191003766342124455834449073540514533822106741095169552295639635692895244370307915007610157729438957016410386825355701426264796082982725895399549384632527690450178127628523981685003538036887931637667201143512722439042400784789477315910334656131100955825627150330939755968206376118873321190362153756257331339531575721014083660183012734875432122422527370187515127456623506085402791555794036809963105941721898982098033512333093281042916960037774555833043507147608800230644968653215730277281493652982042802551016953316327123723370659157948317533947075675079091661576096561140800715529713743081238104993751835425487505535359910562591931530586108211680656397137081853273146215878030457846746218638403082930148733366758455849627839369822661915603173976579897960826711807470739830081397761068501345520278571721131050800581829578995413379359271175945661964234832150245886353798954375420822913806634683430313671810477528613461449622712445675645162270574489390682787644642671455869605029553493743748215415463891072989613029647430890143006253159050362611231988647023728488402489265052452307095241856069575964027570674370488756966649427106202982003856020808086808254097000427750446070779150585325781990983084033342780089749022170353767882229346610233964371428685165332486277986743386697657431291504577941045606815825547413899378587348795311340317283699628164265666869671349141000927660613502937252719659816048722712565458388938436356984655918222612828902781158535753535902667142642347668672273815471048665317012740110335828270967143141519276123801575973349330009725925226231845036598546385505138708897525658822500679233465779389641113243610770507727202196571692827763406850283785790388166022874023400286016912142948828131933448236150837282466259681775270665242161544025495500638815491929535026037466450676744679359679636348092817929748719524795435874769363844983760697047123550936107425292937248362384434619714200217906397556903590668130222839072705444853062899725382909611948972615012348123998964526585646982362074612221429777564443919416218315503925763063174395139950931493201214806197241350935416619840787978550946591179891306968628141912090409757492166172086922986285106850481285856046807272083555250133870628561600530092180683433248609949796347588563038892915034343521953405593716961830096588630481360335243451107000650750312970188250531256586796330214485885377972755252092144665822321663151376257097944327760043030044177272372244821541131698911504841906070584800879152820292901766537477699658333907694922536903106759413140182491706604737605902007438875287702877808345506565501373128668332970986838178029688123287318256441459138569162895398331251846599716807945795969918665222315412482288414290908268)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [111831704900589660690280046864340775511461217817384130393343923666195393385067947512204383369669224467,19974954502179796193737203594455528977976960004315702795941637266561136072238349527100,571203542291081249072986258221022827847347779218359698010878031272296663890473595998512708479878378399808,402582038136814802204469320,69726994908579254037229767849245950664958843054553727122443331833201778645116278036255594032203409483,38944762048520955777485351886039116,895967623866030263477014327270713577008204567827326940728799168210647331865410068684236090080965947402317,1069676919372557115727129192526,1077386947648619235568047819757180903331674685901642055293351683964919937113626105097736913598160715229267,195846616803424530073866037025320843347672884652116,33103121022758153324481315750029402,8511596058176178471351477155967736472340166149960207705550385831340448563226360130029194810861659,106067228877151385419309299435674035805658289848732960367650910,656327998529531474799479750828893890943754309967255575103252584708590923648605166841678718904944799140472031608416351,80118163882999447607358368021105211296845008540924752820221262778887367597404975242247649713819577808408056801376,116206206350155684539217734783152554463076247536373930431453138080613075965673233107117006681658206306,2852485863693410373925591328867,27748455837436639403337035805304933,493794722785904201066943527777932734861402110602890363440701611221961433146278498098773972801449358789409408542681191,523368022165282605617252564452145284446458722821283337506930804114570321744848304565053301614092088846324908876212329,895967623866030263477014334681407398624390851509607856765108244757606767941440525821088464140447472789620,15482503037085149974412205475636994537182743026838266441244089822599137889019978950902,4679299418448537592405903427346619005725473007356802646120086647743227600272477935241534963155220472011008261,1225137493077265734826561461115086572005642,7339766774710519918403701429895362180285929890191716359586465674265106369547487362371628596444928147791653132,1225137493077265734826561461115086572005649,1039013190695334286052432177204578379764539644935037572601213614688797140249251460337356613906,9101173711790894859692167319244151907527006457970896103386039289247632180265234681588618542707449342831208725,7339766774710519918403701369001686527698007520312082432724201096056485324850828509691804690232210511229987094,1193853674575678223481153965310830046189502008869122755826988775784396189886995050637419622028481789012247,8511596058176178471341524395659906087031108771307828017876381286334716754213704809355430968011129,8511596058176178471351476272422876092810723584405475683219483238745845370857729433880304027806112,135618056532604915489566503128165233714298255726715346832554536106203279225609043361335324383417313699,30505982130226771129706851936807336,324957764282061217068771445925606692629317065359405773219119231709254480610300442538380924638149549750214077304536903643360766463]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 404995526254476381539597615644297267699465232773802232065099700741145389542351443257306053978635030084642470425043507449101161055943895580654096378389023877565617262433021382152159007355604525372338631838670944478223199128585142250341011040161835996051999132423564666507316111523265565789812560437983055676471517440089202442478052925048605767927081975080756188450203617615757116295558842182370702691752304320531018445806445107896275655052485269062190572351191199228800273854021108137675839341061142924344603738990157831971271870009271652314801898719035057827153476902386762081827420711257236278631524566191985855144775372303691996469063690332555258224581215979179389717007238124341692272706537350495303073653148489067691819676339454248633224365124785780534043286227429485188046995886101944124560880292050858957437970134069458733701556999619109907702874267526162725094887075869509063714729505141054689021379354715828094686362937782342501813491997924990423621675757196406846791375693546103207684183532618975570765042694332856062680082155034166921585711526072945100278865213325515017037254665957245580057171711297445533929681274118324472041202933845512967127247378391300614088775807445031266925150276893406237106106303259669928543326851718350102310798955844376722704924316143549860964482431922996517783794533098039422389387754755265889210559508925029668430645005883032922616071407715226032396336524637372422657524478026922520850884076428435371113000166692295865669595317614778217394362799396522234092080405620596450252906789788024803522752534052799828623453703070186300148064871573087667907448035602134950000248948739576630123277468822545288273107228307428092070091407018648272622539246647601090360714521941357933476167665565797952478264700271556113535730702312182123182767592347079454628968320425102916684554518345141981460976556562143600575829313662389157855815416910437053296705485765420287116879285223941271193414753883038128795598764384480571687526070246858736186815566920726940915405171057117981920412118432415130879730591855864331664500979338384311205213725064674305559075503988647535039134815226542682327745136174427236788216172135873223057904661073686743701961231910719043690326457004198894353003332819435610714064514685392993253049300939716848162110398538201491854115838626827238702245351149394274699589027664491976923852683476392607662451989549420741657585842024600386090309318884044631670281617743803408810794788173328183505962530689114046411476613886234674086535284809321453240485139686260402584509998806918240413889978775911184678351141011258062808057402952963673973027986598102886403375857505025453503608700684144336450430527770706308152628765399401713483960092807780132969121457229870435504324321900287492335840832088976897624208568803851414736457001951005078949530094598825891483864249656483066628590778754500195380532945120778750716966291737074031590884813507253648756871534694178070692419082452471278810955999238732378292405650898813719682397)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1039013190695334286053647005910995616798184031299496543361753324962984450147577855830768331273,571203542291081249072986258221022827847347779218359698010878031272296663890552827790165704979184862997002,69726994908579254037229767849245950664958843054553727122443331833201778645146503838113135173570767371,69726994908579254037229767849245950664958843054553727122443331833201778645144085986473905915221355020,4714342874379803979978128140813,571203542291081249072986258221022827847347779218359698010878031272296664052851728372485713501542695414286,69726994908579254037229767849245950664958843054553727122443288275064646223079169495592534304870214160,69726994908579254037229767849245950664958843054553727122443331831207612103202492807542285571201280529,69726994908579254037229767849245950664958843054553725294584970703098727428551458155659300094368393746,571203542291081249072986258221022827847347779218359698010878031272296663890542924269851421936985670003219,8511596058176178471341524395659906087031108771307827794749141931530616273030987722257700216744468,69726994908579254037229767849245950664958843054553727122443326388019293912208404685683868605987531286,1158017758700833356112234888821734937739555680913368363274070874910110180158161276651504966358740116810263,1191613929833500419270596523030261601911380363371888106297570711424567058225863690832218128757814223546904,69726994908579254037229767849245950664959445705366174073593509676794026373634289671624148700767562265,1175935716638255789796694427066282491964528844891245559553270787717820515127602564214551986304912973736474,146827716497117851601975553519665994055418529157478192622874601097198002876860009359134745461153442331,144640465772334839677603051292548372690065359726584980186448830490788049877660633435911232284130388508,143546840409943333715416800178989562007388775011138373968235945187583073378060945474299475695618861597,145734091134726345639789302406107183372741944442031586404661715793993026377260321397522988872641915422,141359589685160321791044297951871940642035605580245161531810174581173120378861569551075962518595807775,145460684794128469149242739627717480702072798263169934850911479205635323366165389275472213236594616865,8511596058176178471341524395659906087031108771307828017876381286334716754213704683252439962462754,8511596058176178471341524395659906087031108771307828017876382616211809106260731854777018820438563,80569084058892023587113148295688764006101139590315150235642288878397424347566567830817414433606642997563949689380,571203542291081249072986258221022827847347779218359698010878031272296663809423197838482716630749733300773,145734091134726345639789302406107183372741944442031586404661715793993026446593427406551283963814586918,38332820835930419956989160876823502894902743565479039234265704176099331444860178028761772668054077568139544078887,1193853674575678223481153965310830046189502008869122755826988775784390872650493357314468244334559207991848,172635677632756224304678617840289976783502936096864682068915306249935367358981210807191447923416472608180484273577419799774997033,1039013190695334286052432177204578379764539644935037572601213614688794722693084415223276874282,69726994908579254037229767849245950664958843054553727122443331832537164647251628050022002385081182763,1039013190695334286052432177204578379764539644935037572601213614688782632549210366212848069164,1191613929833500419270596523030261601911380363371888106299397588460340984733258692621080160651557386431021,69726994908579254037229767849245950664959445705366174073593509676794026314199866945542959173493434926,69726994908579254037229767849245950664959445705366174073593509676794026353813948202675127970265410095,69726994908579254037229767849245950664959445705366174073593509676794026373634290114670285434445212208,69726994908579254037229767849245950664959445705366174073593509676794026304306020989656193562893724209,38332820835930419956989160876823502894902743565479039234265710163872208671815086406037947947767719457331557280306,145734091134726345639789302406107183372741944442031586404661715793993026377260321397649098459643488819,69726994908579254037229767849245950664958843054553725294584970703099295405346211528232080640930064948,8511596058176178471341524395659906087031108771307827794792702063154207768293107459385916303452725,8511596058176178471341524395659906087031108771307827794803591098895677799126001518188788059318838,69726994908579254037229767849245950664958843054553727122443331832537164647223820099803690502063237687,69726994908579254037229767849245950664958843054553727122443326388019293912208404685809971596993079864,571203542291081249072986258221022827847342842302904117613605633858629249860012336292977076911891919514169,8511596058176178471341524395659906087031108771307827794749141931530537041239777447616162761386554,8511596058176178471341524395659906087031108771307827794749141931530606369510673439215501023750715,38332820835930419956989160876823502894902743565479039234265704176099331433963831208796371141498266287754623167036,2572472060214820866356471446756869207777634511162608033202565291717667019795524923443474879180294446189403026968199408189,8511596058176178471341524395659906087031108771307827794749141931530586562470044873131102637763134,38332820835930419956989160876823502894902743565479039837112735910639169220385692783198150325815583304049081035327,69726994908579254037229767849245950664958843054553726757067922500476211393119832906996784521894013504,8511596058176178471341524395659906087031108771307827973274892218744894819235797661506957694052929,42724575324255069250147297574293976322599746508648894061300954657502151844843704846516364333547815904624950873669409374841410,1039013190695334286052432177204578379764539644935037572601213614688803184878601754854109063747,4679299418448537592405903427346619005725432564145390531490657352569890814852815410719995180653744057860860484,69726994908579254037229767849245950664958843054553727122443326388684070209025625672073820527585765957,69726994908579254037229767849245950664958843054553727122443326388019293912208406751881352042913049158,571203542291081249072986258221022827847342842302904132587055729776099903152337925505628863884763647289927,69726994908579254037229767849245950664959445705366174073593509676794026343922520246001544207691524680,17756431249283260394194670364711606531014745881734611187773733420480536300836962559015680359901769,143546840409943333715416800178989562007388775011138373968235945187583073378060945474425585282620435018,8511596058176178471341524395659906087031108771307827794765478144247988669888745229386443447708235,655096685835894147324096030829246758433307241433052347097520350895362207099857955191343261055186744439371954733034060,141359589685160321791044297951871940642035605580245161531944104293557891502974494012326570180997130829,21073691117279812537192214091832272556579948254011802010365637969962813398313136084862237295176635880656907666845164239956558,8511596058176178471341524395659906087031108771307827794749141931530645982383004751769668621019727,17082784186390802097235440072357510630998743635892753249397499290725336611225762687466727952905453578718919399897777799081629472008546896,1356792792903647535003375213267902273519526551212389402002356210853818078755444273555007711825,1200572908802211636112826292152535379023866945360826704437170667828421559311694758774684665058632132569682,80118163882999447607358368021105211296845008540924752820221262781810415484448872905270372015509256066903113312851,9780049302123956006757613283826319738384400456655853615749665866563399364917599308888707985943132007651453524,61332557080118020851278948365364708572824634509037568722608558584301413895599098099941541825847520684207119641190,16815741970008914239983919107045335599935498857,199442100303361528654282711814709171072588045586532726716884907633922444888720048595774203,1633829685685137642735883826891577703422526252750956732088871311966038116991615844915974613809,38944762048520955687408947065432884,696981374021346674534600306441713573473090,13384336861194500371684025912295852827098722552531934032403071964769477016253706922910715320839044,40242826342709386692691399735159685,571203542291081249072986258221022827847342842302904132587055283723069018969741642922729962163226407971718,69726994908579254037229767849245950664958843054553727122443271938851198604704790395841059833572862855,13384336861194500371684025912295852827098673506680277090827073429530181423390579257484443971070883,83086567452874292209586307380886809513,1633829685685137642735883826891577703422526252750956732092196166926402282739027319196787780526,109644487566905347044835540273527626359592333366766736295342607063989922251464978888251256824670563274,1200321800555073071273647603142502478373814868480469965,898207368274394902702524225549987731489733825872218345723378839158394585235218981898599173816928157412311,201350319344587549038831705713602895067987531177877681024471804621554152471058137699465969081796070450907535874502370273555879093960630709247]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 3979528436182560440230995747740052881213785371232646004771926220240088228161509005337282381045277310571676192469713223682619928869266227597096730840923674209160314826240641444068007623901719489849279816201609788557387563502232532194741460702470589975187828616388391959956395069116478027759848277046140489824591787366789218903642265883180971903157674342704931371341987669410208115926867444863538273455108298330070218639491561099184989261683853212873662781615705272148189301995151972231964317706690672472056530448449228820496505883881128609902293599731964890569898823319068712788626593017756233015915261037184772472582974684171458273768339741150362967723304751600674241904955227731705395907032301237810635195064419052174983255816094983570246879034606164134283985918664821805646497333379516773801092487007245845425908814232791088697573092634343537250473552197342909312578819120628386240554635914181961226940570844348349715609811299943180955012925469519119634512566692888604261579676423182440116456102610479159310148024092426928205918572307380108559299571343534138314934964275069960119762619758991060039424156114136084128186433703117042442974405677211069758791540459875460082897709690292841111958526635036393709822446634272705677426401882558917386556711153290736468447398811098415413817215342835135172351086211372593706109362218626499291555196491123828238238726844274096550136671590161819538339516313748097185255699977364703977809858659521675866910631592465605840445482535670900173193769096370167075253457599026072366113419482654912943129855665790798744632463044712597630500928781248718962034820379296828844294548030897595976286605070322950181329653612527841405960431898676598607485377054520843679219677409170599238591301099854781761494377008297193239234836462451593293905842737243412093843284888633537855095576202491501029861972127103283483536256838119804686685227990477437089868802191200097643700473360472932257669596514158664987918330485890130008346168557105963041023250920137826430279258489494868405010702281023817169667016952060895638455817490683386513017049116860999123791001879983346736340277641491043533307168036768296698368212720687888011187769939313140816641121707187866483612492943181254034667081403852493321757891365709724571398676014472245186031003985169179880887745143635820356710010375215899757667912984166793853378287762983823050602071307078573861332497142341356564230895485381148454711042885690747197335604640076444079786507780073325910314262943099695544576171294240461048778774431939856509728343465543456279430969345203063301665065632101949826008783671750198657615481576088487064358074661689452520523600835865218937237776724188162905486252620850618368215389420172798402648086065349168485023753559268801030915333519429857694146128371554327423085722954587565384789363047999907682240605962764017432723362572142982436438036749345350586237781102912240492038085983431894522678645201279626146853790034380379701427215645470913623817067495653016649193229581508356982436712787736923993879871362729963032489877351427601620873561971480384477913553013629764889471916633536326649855505906902571722730901276)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [571203542291081249072986258221022827847342842302904117613605633858640548297976508077896759271904302443726,24345959509687686603305992884808446517922375392183016718758215188473670713950068649171,571203542291081249072986258221022827847342842302904132587055283723069018888612004508123406590217738628308,571203542291081249072986258221022827847342842302904132587055283723075001144839015361295223145252777995479,571203542291081249072986258221022827847342842302904132588517766614978027805304896090479352512746730138840,506876872688967926151555479303217893757602563304115717619648146652,571203542291081249072986258221022827847342842302904132587055774377590300213584208577065409181486390815966,38332820835930419956989160876823502894902743565479041042291728225236898288999948639936410925371880737664888057059,330047522103732358644608229,135784726042908838458393784051916103539729658284472218884505518591598029271115776527543566,571203542291081249072986258221022827847342842302904132587055283723069019537668923703374776064497621773584,135784726042908838458393784051916103539729658284472218884505518591598029271115776527543570,1112348475743509204651161771113511658974315151107220734723710933162467901963746956639478066459,106067228877151385419309278831504256482633162117932760737066268,22149282682604647735483952634834206,1112348475743509204651161730658776894193350343972477051926019356931301996846894103832358399353,16588386674299060867808919574322122877314756096335690142974847454697610750723444250877579541720558,135784726042908838458393765949557726341961711910702765127687909781652190343258837971217905,9112358713290827404502316897556700317231926017822532009405187783167571293388206868074474011471352,1113269070263140900596089205978779592104917363905316175505772307659168571428511556929173857433173461413375]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 84168943387670469250972084602964599455563701937016393909703108189781084804871244850442861484079842429212337314674312317288794373594793343353230989674176631299983394199667750978673571307160041551019965567360595320170535846526849047997302597972934067914784442344357423295013710628135727218758275891553136595014380691967311023395585015101245794433530182823680515040848491820350861941049650705931865216930131285071843729686616528549756990468323694335226303248831888148352873829140727287592484122945684040601553661730444694195288281854597266820051715553413863900400731856471607185256397352789397460316966417955662494588094986462908363101139385972075448484196340365854500734846599446945542078972463113481520257675008640326435864532030060239793957321393002079031129034124793650508134785686640549166471801647109660024446174558363549326532126082242500092341317621213984850429087446504092267765136022100142677142074484672977808480782456102038283009591733003745108755824388629098726665634728818017002718191563974527994070129984493806973042191017211556191431794572988949511017467591055510936273450876433621191901797327681872349318552101149660593707148195068782797519959796582003692840939057290780799925057030759000350675166152115153291234167969644823580348753770810590351211527695014999348721737504855571225715297072889132770623134205264081756152741695852617082121202566255500338471426510612784301043677672383925077916947329318517729181292246242967885179388496476202750948375823598619052756505604255233906433304454914162491048600158934483000037985815532575239022261319576520922447867896429203332648170175544043036366210448945410243496781564379577137642686476722632648006999570165702065968780650110861366182225209861426596322098743749565008891228022191219644529721209911143168754963788283525691365171772822230681295076941256127426693642949174802698698086591522943642770588911692812459180773182287586779475001899813072595075680104999096333916921579801020947752666350909160208350776504132042036932272976393884280813927306502077327739661755823387487291517300466124259518137123072083972013655343695360115431569781889093355305752903941282572654322267271843575664079649754124183877039664710869440824815702910882920438714473573837382432731581528754227797777383623535390411985445410069868978312169361951565787740551649844264860582282177874507867925188014257254648620666131416196200775761696975233972387304550311613778433216441987997456514913835349653423537584740722582331458358687692223505560865929485508442052679960359804204052503468675686072212791863939260039675639818910915346117968078089769918760238733459668129946352077300948996449700436776804726011845260728029554395205602802176014086319306462532002068445382120694147737115515361738541650898595115230166909866903953718987233419884450154323651964141497870715815872468185837983137078565615441890951939602088160365467718412459743836669669322424)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [69726994908579254037229767849245950664958843054553727122443271938851928820968123427391532931121000032,1039013190695334286053647113765592831096196721719066064612937755791485565859670259412800482924,69726994908579254037229767849245950664958843054553727122443271938851117465162855474876321846180032110,1039013190695334286052432177204578379764539644935037572601213614688782632549120274425601699445,82526172306847650544986103974044178329849350210460679326689925294904605595630315582138060055308355413932238810742,16575283940784770319628145257514370891352748035974458633750965549518053573129234657003,1807651720077649358974041761555749376536300,24503042575488942205291808585527022,2384668572621533549006481909425776900337925774205629777640009374546461217556371824964192212225755262297594111874398294219539825667827,175401428183083482408301623105602656685133379579636,49906512098196856963788089624007179776684228231768126003540751440096997104195869145759637305341353961682913832736,6092103527611921016087413284180563937583699203600023175467330297550535904612198068169532833791674862922739652,1039013190695334286055082569151125442742542830741830714457305958203169032081462568031807975383,69726994908579254037407632641933648026897858662976885136267954550941809042205182937170115437520859117,571203542291081249072986258221022828022592369068510820294340228071726513925706646239526561811084376911854,571203542291081249074564743411198982001890228208064754165039540986701117278985460452379023135449756577775,69726994908579254037422454029355916660125407416250961344876838766323522910026017473283472949956947952,571203542291081249074564743411198982001890228208113805994968662444925290308440419958045319808759023906801,571203542291081249072986258221022828022592369068510820294340228071726513925706640193569226107037377736690,69726994908579254037229767849245950686351607552308449742961453622036927939720334373249939143345156083,571203542291081249072986258221022828022592369068510820294340228071726513925706646239526561815483497164788,8511596058176178471341524395659906089642530218787652556513847324929544861101549220998383835131893,69726994908579254037422454029356037988113334384978320118597915585746393457344256892171089834860982262,1039013190695334286052432177204578380083316677098102118715069253531434954309680553395174354935,69726994908579254037422454029356037988113334384957368031125139761511025431582436258801302385924878328,4697656369089957537028035758403615550310224642901018737116786233188599506554037430168222579886107655420358649,571203542291081249074564743411198981934487068924135453039328309850498143612873893035679799158162596147194,4679299418448537592418834378024542060559484749481470900477380404102156213991371856272255152193492712769564667,69726994908579254037229767849245950686351607552308449742961448177519057234431196675792238344574971900,69726994908579254037229767849245950686351607552308449742961448177519057224527675623477290414664429565,69726994908579254037229767849245950686351607552308449742961453622036927959543091037471009322687377406,8511596058176178471341524395659906089642530218787652556513848654482306790103476028256504103677951]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1711856600909351445115712626987775175787726665430256391967319733993465302800541181951716661595080259216538904571793323838946689266613316930073402896793017265763416122882812231925296559473098458869009389157850262450662701089341844600442934313995391991260445218069600635228626488437905665002519134860456986503491730673027720651206306052631303258125325760500760202259302270962825271830319381788187316650441750126064000966560516806252923925855766795334523568824693918046466888441991408404226072377347338391474012572356093344490160005930412003775856701074455272037950287836764750039683947614761939657028890993096178825890825501107740573887561900655385847881626863587874323425314812203061715126034059791891022516879526605488010372047907525481073959366432590157965297743342712672723053359746291469160647137034110086095436298468015996169350380666175100127178604859029255291358322752854322059309773648048225421980826102247849909779017063573433068292248322529893280486069209815309651206006318075463456557105632818152421488634064526242536121920393801297707376707424090990146246397656978679036658281195427405401970074538688362887844537586756610733276459909658548439474533975553037245088358486415190752314443653352991370696301222598915969408409472075283418702120536836850156911453957408650199610620631784577594623889004233963139945936968015454664185092336552414544475163487237634758676158843313221862766926253083916901283356995633206448015118132507925406286704395080728618275843807929717943144399414521822732154828593425010846301342905253137031485194959925397082928779991107903052061149779073505034522167792173314349726713333329201841532185000594873510580951725285350428459662970880845256424757810324018147362194097230970743456871192389012617851988597109240339357413709035455017645654524223898231981153233379813119203892262942462716303112393062680003529760174750732205732212730133940379664201024331645091343250628424461135721589547635171229668242365157160279124885972240593337817216189296557425797513953916050759736873235906052070656294345098020975949601468968773489031866075569970919911593704311920571975539282229368134844536406536721765568313151287680893817256945962983000332444190326618612873141947777521147114650771411649531213746987484772968068443037029753497184204446445104041479085926056037785176734012115016733161149741099066037407293823998309312076233839676083680295101996919682095684617467878817681663065561183491917477756818591506015311241078004557673343079803110320702533579695713975089335920553003172653444913957353573499232147887326885543623409163193393533423867720496636851729843996637064555854603011668544746176168839086806304685580740865938326403352675117800832695734527642878881657006632221348573318534844120969991741970582160071353872729796427837999311648478768699815281302207976501370289662455952372095285447026265923125183099282765410230240324297983759088167088866455617968517113712440398066002304789121949)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [35534330794536077216386571727261659256063314195843261425695357114850383750236835067916226370710942384030388481238331706945536,69726994908579254037415043335865759554596858184403292992705330403761650636494417267207724977554042881,8511596058176178471341524395659906089642530218787652556513848654482306790103476118348290544742402,571203542291081249074564928683969516012130090509138410238279015151139620404773266142419576038873647656963,8511596058176178471341524395659906089642530218787652556513848654482306790103476028271899950821380,8511596058176178471341524395659906089642530218787652556513847324929544861101549221013779682275333,8511596058176178471365045657880375729966480657357813973343304267639710639920368375356726620303366,9101173711790894859692167319347894381705028384655094232097727871597627305689512804983244955890027722610683911,1039013190695334286052432177214451809382473249195222782744640202780064111309425295542594940936,1039013190695334286052432177204578380083316677098102118715069253531459133416278579946780209161,571203542291081249072986258221022828022592369068510820294340228071726513925706646239526561811084108476426,69726994908579254037422454029687375732652615748069744241802093790808380810268295041287310729879334923,8511596058176178471341524395659906089642530218787652556513847324929544861100811189097052774707212,69726994908579254037229767849245950664958843054553725294718796957677494675356262304974625604303433741,8511596058176178471341524395659906089642530218787652556513847324929515145704165061511938496901134,571203542291081249072986258221022828022592369068510820294340228071726513925706640194602315837158270808079,4679299418448537592418834378024542060007318068626517631298177514295280792476663010993379047188127755865796624,69726994908579254037229767849245950686351607552308449742961448177519057234431195937760323817495965713,571203542291081249074564743411198982001890228208064751171884187733011940797838923049431398880099908562962,571203542291081249074564928683969736921924853216763626181388226953166064335976547569226492525950816858131,571203542291081249074504035008317148999554973582836763916810018332121367677123867745320279808314255192084,69726994908579254037422454029687375732652615748042805112604372090019469376147668737466831804626481173,69726994908579254037415043335865759546368933467126768803527825130583393345690531885092772323101093910,8544987156874335663866140471765014104574763646353663130765759738371033244265881297870157537980512,126832664879801548590708321429580742522283060393289882135901606225972781876179106112057489,38332820835930419956989160876823502894902743565479039234265704176099331433963831208796371141498392397341624742034,8511596058176178471341524395659906087031108771307828017876383280176710461813316022607159534661780,8511596058176178471363236406486019626947229646469240277380363600300607667093559721507936094236822,69726994908579254037229767849245950664958843054553726757067862606125469123108224416751600314745991320,8511596058176178471341524395659906087031108771307827794749141931530527137719463164573963568394393,1039013190695334286053647005910994210727395304683005444144922526445707243219976310285546926237,30173966186364873816064378605279003237849595909339435282513652417690383569565694144826,16020941782597520952248718983120207472457617833437362313549578221658559992345150731299387321987387,6092103527611921016087413284180563937583523954073257568791595634242242136873240323653266133956029615083467070,8511596058176178471341524395659906087031108771307828017876382615562712539129577713162488564003137,8511596058176178471365046872709062401751011336175774156758508786193275247736121477507407987978565,69726994908579254037229768755859458658651704948354728295322805333058519549097608484371658314707218758,8511596058176178471341524395740789222461049217906688056691956406307244367636688657342873905246540,27099507848503397319595285457350989,4842033775795162081639669893867076663952804638509973085389544542599029326320141435858473500497709821437213911383554502996,127613352155983907556868097922602250581,15577653234929713199536579652268378,30506011845625926032568558944956763,1731607412549192974876769219935230667343679902913248915554134210502001260975738283503986520424,116206206350155684660760522340019483663396255520841464455151109524066535667182977055673003649330688485,35121170814042171640186857210787916093654346110344152970008235675660457497008299938043927171644715765879129779333243865248255]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1025235564321019639682450405464295276549894650359510316089646446271825512221519375606219989466675651959173470486234793197839278081773206586970413045573564880427979201035477869568113265860664810999771433854318799789682674702798256059599498557287702939582256823566981013686891268729295718314173220735593074556077686864141565398217016761215094298806631109755664987304793481969065135528050443327792944900419542168361129901749335291344837923527297461639864112816884379466429451772006095046081771228722435880244087400349518204642274918575940202229161908518754682941177456565081762045661043299498233505315649874448705995427721569604668840701964170893614594705009524806768083840170193844326280624243050515910453549701270975004083256797003760942156784450002663403764646915620170732990369047956780407274841464088927221659183944390163208100828557005595166315641792360664457117424346501767434797175010426502826173599020147560223139377895136746308427266828726774524395009315103652074850519609007998526813525655907490546109144282727980385530925450420812252989236378660407805183737613291502771677144680829278335867827263803257738854036478433537459200818679130892245874647079323199556114878344064623156134114686014399663459645228296835097662088282820183489565193017530281653593465159516263915660013015665595098411109816521145120152883585258569474942732079165457146360271728292262193275755898096341097723687596572698515805282357052851603413755815629960750170723511960823792055121807922877825937354736589651727200270645554758321667627814827209531146270611796801559148227265184646497353830524716524936193051483498931953322250907492750172006548649739584265788014303209140429186474373619576419079557459936854350758339937827426341647954249707148144338586554146527583835979463051450256278345299073993962511075477112472552374812106190946901297319861852839895901319602972852563577395342841065284434062850937897564098902394698108537005231499769048107083221403562845045328970564379315813273515687456721612796196466831721380822587657618260763708215303359381464953031815557485147755454858007044140947803813797196860942437415781109992858102057284280859032763752029057128269856983697920475736545906142943789538623087721878331216991164612796344798358845340697461793183621751726044149996611975718322586118582849595027401007248911068855166413302759668069193764699889926665243200728186603064214794263095095615906938185198033932587287681755050120736890321195425745132203137165094539880912786709824344213228547975492348696318197702550782094879033719769450590771934900730266616421292610441397418917513292507623250868463326409866561319330128639299357705653968270093333967153924142896994356871239074489673543040321590303708300384285006487549360189520520200082089999533712547660148384685518229078368606691731740501520273894007533342560709345108815127184976808233126189566083737092098588336614584379949983773712625690450818664036394830969022179746227821093596381701273761466578312297140371984375153663437181456386)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [211377857977196408066011867667874837322226550024136421516506942721638520880332891083616837,38332820835933154087319937016174746105251591600954475010759567368837081552962179171759060376177025987296974975559,571203542291081249074564824934257890714555302346059045737225902732241669453016548594936107885000160031307,69726994908579254037452119420837125506103309845777099426270060113740796570829197140046808440545325692,8544987156874335745390107429764595864541344562284217243310652725340635677654951315765936844288637,70000534789114558426265402839476322268351731869525839001573756216121597637791422280445905884349051518,8511596058176724898883032759618698555506732310885266388232254169977600779015987105940633097974399,8544987156874335730564196657803724784211391267652609263086883967124963274330159480847750047838848,8544987156874335730567815381690913532621118101988709157741602237176768064940085859992085674963585,8544987156874335730568720007388080065799697341088452517794131366226996652264946470116665455653506,8544987156874335678689340679499549207785508588648147721251753080787591270592890543656600462275204,1039013190695400984109833125516326403616309528122622400200683206540080669633414841649451872901,126832664879806071940306197823522627734499023044219911024237316451860181705532652635927174,8544987156874335730568720007388080065397521465318701863135393480399186268118185710253766808285831,8544987156874335745387393552673053481284710886460000614399952930868359628177540088254842626224776,963159966131364389793737491938054948716565871694882394772819612907480796996291738520350142299032000770698,1039013190695400984109832788505473929288932350365409926694250962085186774780689683063131714187,1039013190695400984109833138996299536324373893082345500965237000713327565628326859352152584845,571203542291101620430006789213400624258507635354733106975356910317333370405086561411337149048998361936526,1039013190695371341334988035559445495116770126260999489578176558100792673639183657301943890575,8544987156874335700921421813050778756179394981198255507308505778548789264375778734684887507382928,8544987156874335723153502946615488277705891358398707599579088095894422885266910238427057502663313,8544987156874335693510728101876022222002594669760199926470311117989583467643461296669481056187026,571203542291101620430006685470926446236580951156604395286774560322207946126963166784923966470618582463123,70000534789114558304781899020838878387955264519636579038919947878708377089704734298186409982925320852,9780049302123956006757613283826319738384400456655853615749665866429562212660187833615068266921863070766707352,646496285394509402649092866216998508012714254731136192092084936111894402088713065126834744873814121175348947642856091,4753998062509238268276356723356,30830530399284352993549892046992030,126832664879801548590721801402914317842180393900833391951725410602598292196480575000916639,1382959088455482743060231832399400340236019821529412261,571203542291081249074504035007412302271257462246852482494717275616302439850504198754496416152649352721065,8511596058176178471365950283577519225277469591430381400220674615566208617813234508633121558213290,314022468287942000287655205902938135715043275288404294345627532585943847710445928008588716894122426144941692210492077,3046561925523937918860004803432289032526544040539669290141065297492272971802604138002274794196072585459918519801575748270,1039013190695334286053647005914287630592389100755920932256513607708028724637945275954919223983,3723874771756197647669024043697,571203542291081249072986258221022828022592369068510820294340228071726513925706642612749229081180558701244,571203542291081249072986258221022827847342842302904132587055283723069018969741642922729962183017617273543,131243555083038891640821503195843648106546550309795419212904769489766187954521344894980443372307722987,4842032543881241558804408061561045011714917835374344283331047252561313866975937526639723624218395382461991865640571482972,21073691117279812537250456478839870459996516153722754663716234447842206046522592040951774319102827248181567006957236771730277,1039013190695408394803543976750208560618578931486764031395146979879860482503524796169210409878,38483200975584932343590610149738744005942579323064423203492361470576132003660700315645256271112888865570133488552,8477342088241595388162669443882837651677494660311692749499414993310564391181701699028687862111737682776404938,1039013190695334286052432177227615845841030924911049521448393082233776386443744691679112836043,285803329681024797528875605897062626254,8511596058176178471351476272517244133668537429717021010869964732207023557738539750936832303543295]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 5900006677632740394044417458885327058479699700888553908346279108632327630945482749880497963688501810568601388208713197511203029752601578887297402444043625885312658616693216596784109456711090609222164706037644091631435957168959143838066479224149855474672769934639055229999223905801512676346991601199910806239448941173049813248800062531508310830022690872566459353622879342628760973039133567585829267301380497854096086685507953288965617130858143049725569140022044714766230944804900755729455714552140692320777478623551648634194630687670947949053196114153585890874517835729368727362336669105943458840786190499460314125495302542321991603934056494263970455342530946127467120523260421259335471033915143822377657238431983695554727752020079774059179165479218338016500510699700301190828928424273000462247996831403198145332830581296174602970884328396423074605366094092420680494910621310852239771797917555274696555854587922919345720210492986123830541138352407715668636853870206130787254477117494806821124081672695421372723726871070444862039799165183838916874170998299423368135552478929767741248228167656430297743837267171141498616528549090971753526335649764980639893094059206607914076329616527828149322560811206660507371371305536399573275521998922561367583027658230821754235819380171006573506981776673621387375234321437439562674774600744517816501969537069293144591777228011299190213054130385288397298912410725607311918849569367194490451556670026932284441957271674349118560842220562687647724282990765419343455204032678153701545819559011011266534348984992645145489180179175171913371748517340433094495378992473298525975634652081647139723487488410213778389952085831150649025423810385048462409694952068077735977600244318167373396997124934090489253966273046348899233887439709525500991607666117804427673387963246020540724779307088542867395163458597312836275244761060816011731377109561160641158450777014771773033149419836983794500920728292504885388277304683885591868652857957969844788345329200721640891476110818344963666990770091857221536614743299114029200027553842946471387850585053828101055285832402045372381836728726867507371150886201369574360267183005377019912941217646233740944711597752596273123373157022304700100726893294443673571865406379407953749966202421353177577779155187898195574185330853750257584017450168315142599260446923917986134250676297541120905624768476877963711709252830914383319034148481405015309914208758349898940373572730012796115075525623765098446345864090743822288780116145075508883653273316884155729883918356139431013459154669159935057853904140030548651050764451959994782719218429455884235934976696916367887091959461996780683795702785012108880516528440095295585363254490629944473440579145802173166008516520018058418565917709566275204338233421779878821343095382486609898082872689127296362048998047294515733490353042299259600296737593147305352176835590602005702005795122111389008367373423632769887816233274329203702926828299565437559371769946034302789841827817274615956456034600962244423760220866871692490611666856692871023702421214225279459338423454713748)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [64636571177354339336241853255327349447107426047931060644381485963061951341556132808882702709968259709550507176967,126832664879801548590384798778565820202334971902307281453116940619071447124741036995359812,69726994908579254037229767849245950664959445705366174073593509676794026234971704726462570949752501318,69726994908581740775147290520648599766038181794926246243098062170835357045948714392957271603775911005,291097237868839544556455311209201281779531954859085666215821456853816066596236795039574244656464265397378531089734029765553271911,19960089889033437212155476648670313,9376393542975105834621243034355885140887832327959660706426376730753172135093720402062982239294967275321406573,25680894312502955258990,1039013190695334286052432177204578380083316677098102118715069253531434954309590461610343904368,8511596058176178471341524506330500324542444451703458043862647135383120062145704160678902163944561,69726994908579254037229767849245950686351607552308449742961453622036927969446612089785957252061049976,141359589685160321791044297951871940642035605580245161531810174581173120448194675560104257609768481914,571203542291081249072986273058694286091969725597311631327590511935268315517074436133313111649471390921859,21807424399974286934161354527861880685696550998007722520056480103343309363987715808163335644420987220247418470504740902705696250714502282,312758719854158410496604946734317273889470241901086880454797167500247842757482665209146223692940234047454743296292972353778988263,9456561426596772802169527812690428811875366135,1039013190695334286052432177204578380107836605751956340448802805965862872461700722971495216488,49906512098196856963788089624007179776684228231768126003540766408431391243415349529083779728938007314035126678891,126832664879801548590533081776244263363617724795224254536522954878867151540546833548948844,1039013190695334286052432177225970341283682778278373599182439867296528644768884314532737037748,689600646848432525706145590592094587046409015072174619154752033859307268173332788072793198256260135209785586188662203,4679299418448537592410877206234574781567661870941653321432972002322611794192768339709484935668830284963493325,789934996327617504742216281321682743534171767984096483009351792103,38332820835930419957029906073473636610602286046754024009178906643026568089302723528974900382591306270169886733823]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 65217148929993770306028631842108640545422930450328346665795141007325567327964356096991317194218320677891192283832619213312631789966652087738921512426540559367107671951645721378561181334904357987604118736171012638079753574373157120128624644383840887861010442598719665085616119681274547402185777970047614160347585707435173790086945531855754603951175412768204515225433008092630721721221383475082103038998793891709490554089617516551399663045157726435525071877852845460386447922331687892942217502077488864173975455968877008059885146777227249079079728802215210400962767060099621456890644972496646728052430140628970856898210400830588535897589132522369177504549438621753888534091931592488519682326741442828866312575391214193762418097125940786342439629428991637842819747917130720964522238148942147739728562779777072943302632636633342771080490831368334456761931689890368832209752672455833761072609820154013306992390341653763183946641427212636965354976668909432098814138920280697517428714918026610893967285157672117645462889145281614408472888198576663982005794805333119911981362572231247209890740477414060846117628946203901662453955437138293643742001621415898663917315872195734175716779669501617848146717830292862498185471802864371425579783993539298996706588458200364992223321870594724864033793352861355827395867038356868872709866123737063611252654909085370813996840502666529133593011403632809253239889394197470389764831155518672865287445562399269955123702184450597747519709129558445850012480645668504944238440617835080579817633481636017229931326381433697390267908589849341956849826184249615261344196481298791757382700119356158472588655169751619236062759449298473575945849021422633486647426530250029142737242350723802307348004994242220913148446412355925035897971050469893546600677452045125596429536303036528692962229433580736770772021422868391160953773251103316797475379025944139069441398422374288677101058710507916849815584989462967074050757543643993071710012038990264014369544944247358648097773630807465426927610834730188731977663946133759247383409513846620721268801347904305843965990598741969312961828116396099368016790554448136172660569340725387376310982870588816965812016775768299010040641409416259723014203158340487571832259673485118967403184026614995854577421041392796987572097701569639773416670623495665226192827468110509755803272994017748241050142931243870342850340920207188951140118288405635129507612834185203868671738558860396417937197496502068764789661507176490539142344004688823337513556777868387497802917705577697453131448074457812018055017429227068332635955258019441348601978629288943192974649346550989820628098799204673489419623870291163366732549268320719708908167463937621730289801940414407906392370193098849110530680779005509488541448211028346416459965332436842073004264043910496349988956405035733680312985024037961856127152153630902342099069863141668613786957)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [844453494795940766634192969542152738802525311300517428384418334395182737375864717449676882518227606943324,3792994762822538982821249473295316063987827770947927120559966652689598346805728539637703119728184966994846145811421705881,1039013190695334286053867861795739423732980811398166591085096824181703217711416874500876252850,4697656369089957537028035758322083444481905251820010162873662962978049162107890255166177580256654845884348114,126832664879801548590384787256418259290507398163080607964941748775127974159976001016280796,30831362340930524570515877785941725,173312929573668208536188136958859385255927538563756489816136525914158171800164074732804712958250593832646479393266339241177233125,2248326416552882041053756667622,2572472060214820866363580312071156382141368123088557559829953835382960324899226870498937900800778268733263003947431474920,2613538739826554213955402848622236334569207,126832664879801548590384787256418259248601030875859078686671583823106393469954876097279830,49906512098196856963788089624007179776685663875891389853428369797899365539911200249508343362321841787852262848343,408834147108428652247352030199867605954675955663032421783742766712527176619434844220214607331577426684270337180415838,1039013190695334286052432177225970341283721691490307567022541656314943265320411463973601392546,69726994908579254037229767850791968842791513428671963927283065356543039097249054564850391550791890943]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 538627320820124030823430226000117919376773095751877451380985267478539491895124166578015914979316596252322253841476824420415334840369437977120458975116032955974842750988047502252957233836322424160413905617640331680014364455299948823083567919950882099790690426588536289700553028710417711355849140529680814312984321984247770739542694575474813986335672619991718409983350808975084228909929004103278488995071527316172962680750559208205931447713733259837066395263488401899451085387124842855538925280848457764464775727791180435173784430248894308856311360260934592073028280716446502278551675345183547037954930899048515143224706685593890696184363563078475859138068449483760001790282023248873101215891489363735910523846482448162066745448772909643833427810621156083607075435404118044890467600250330269463174323405024609764133626728749504982174492841277486390230620258148641987449619058014864790656414622078004680830499334541260169792173024420655198101215037521080956305625399150588722839773379566251032792661689771491711872291153021290798966455957798232167904932764882581883668211124708088571595706659741729845338841463150536546891833762934726371151063457997621901432081624868934889348258832642617931761138540873152808445156085545523322074471085701608266509349227632923053865686169270839828995266214909906185512482001125336616611985918696945696950135715185638973615098403130996426998532261264159179683297218220144015714500682595822300875147829762921252901917235803509212591447489068430737737697778003114582643027652910541354510972751008295552945947731632238396326915714726799314399506588654384074947472643189048347783218372485006772986507770485636701054362253645414029076507774632433264162264370357189785314600439579192286206571961078158854451608610705297086366279946648408847822970965821494792560128561661783369891244641745197632457825690327830721110592232971948004890756698510994150978651439730850661278890465521789362229539840169296113011075101360385204698104657775498001239352402445147629648055287330954640981179924198966354330825476988350320038262763625751273242697023173110798643469500950765392372233118097660646215142099013854141109931775036934602892176835393418035268185208097038369284751708810529458778991225440726683104464356683337709699376596320064515434275408957678306770078165595532557681931506492480487576642293159071960795816388062978450816632715044410622650283473538826787730140163817241900756050800561266539518988385393165967311777783832176681103196014350113204174033115026635990968822466642644599414194668216193067746866860666635092308001442780225917295095603342969177036524333629150758506797415022723536881412952082362767272367290512683588493436786314694204779584925672340893165279406125047182758877599824543857371300397420894021821337294213622661163141547488897967217031808830526500747961969641998247155946)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [763342680589802402414266297541432938405358390233937979,15482503037085149974412205475636994537182743026838266441244089820385528600174832760946,69726994908579254037229767849245950686351607552308449742961448177519057402794670714596260670494324853,1891774277724333163529032022134,10280476623560075105812094393212563562724613041931215156619801671621983855149041421082756040996985,5651751793341827285858135672334454384412602581676754659740366671322899889116759416038426529964818314257610874,5651751793341827285858135672334454384412602581676754659740366671322899889116759416044472487390609746966984827,5651751793341827285858135672334454384412602581676754659740366671322899889116759406134906215681776115064617084,8825953877872086257927513370051114518032531967759881666891188100779447869755528097626943548346147108271798398,571203542291101620430006685465498692013135252477169260845034793450331708617327326894689362384912996481151,79967857157701922280773441263335785941565825370245647839052777208906519421369379295818259498745729127868667115649,371894766299308827985840430106480594790837895573690098894173009947787228003247575439730809837178545487976435955120258,1193853674575678223481153965310830046189502008869122755828816634096531614114266218528097992601380749162627,38332820835930419956989160876823502894902743565479039837112735911370098597466543946360927355239553972769592031365,8511596058176482028216223202212548944296112815551915765049078737621079415522408805994574490220680,1580432800146198529830725433074623290863464470886561929,1039013190695334286052432177225970341283682778278373599182439867296528643735776574412454738254,21073691117279812537192214091832272556579948254011802010365654425209253865909585262293116181642342725957035440437015187929464,69726994908579254037229767849245950686351607552308449742961448177519057234431195937760343608705268089,126832664879801548590384787259029705281868426399550476979846777921046918841540185243629947,15254923985523093775242026662715382655661947301,4679299418448537592410877206219749774648645257855876641920493759690594660887976264766785044824515590242810354,149555756172732373800360571805460347384,95279790655085590837483033114568471367174082189265479227256231791254508435572920328601578922339700286110137579113757516097583216708942936575]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1345285483441907166168006561163252186479770811167540291011211405402614256751549544562800116777943291569861041996614942109675854813666495786928608410954415353720357835821493758824004837520301840095733911127711792304958551278486912579912018518141212507752114767442373643116317847993421243994307712007903374176235090895311495607601051623130314015920287131850814325438832946811318671092476433288906124605802517020287032054419306262866642023446799475334659755266327879468883115069021675492674898847520500089489662781692081338147790811681350422504155188580928421901568736845768649999393428374685490074866496436778166043135015651421226568906901716205634124254526882502602826581247166768380084866162852533420979517688190218600593405468608882678415485100926848634873653668081642052586369429993170737104309847746855845021983969058322634158564117903519525628806835653323226794324267803672889488186104102369568980387265667982505850262469595516958947481118036064862642825374072582430077360139971232450692618229643650141230380493200862773955182339094520032111298448489072257453439465129417291976948235376675148823756228746367898404271689920341787874687835024597544385146436040470834122272453423189273886715658401732689437938797403291571602236546205494656043457917602969274521544031463715328777899366211256813837086163918382240631945128284740503027891232336569690831522105409948842389510613459749675910282129124310112800400413014493345277767975137780697360396945473244419956415021303077449110304913310958420511520361538361397582545585145122311707437868752264973439905408599437725937682321618348553063515147521089493848932206629760285748892650703809562695492795128953856459514269467265215231696683577890536315650983182050294637853998687672760518529289269819945763142920138256728195222766879220352806086809546429672730126082084858235535526817083612664486509503455881732247519049845494269847521519532796347661818770416329682903092092804679424808650453187560223518632625655560802454662428705632669342660100123477515144153688748460414391798937821980346193938501271887037858297181094936368044526470671142321988693624571489466176135230315809977212048537957705209925267616546278632521295784529202957522270918099384286185844546827335372289612895648904980934575862122887867804356873687354950654719255344483765500044299665955485408260060532898767734760255162680704804425515790902420651553673396143012919153913560788478070801655272097117847910463493529935919656063977931873386781967494460308441897099046148698802953681167597486296657492035008158927412974014122702642347324417257576058423424069689874703395711584516927979041358102560745122727269441319590075502140100057136546274293918005224007396427213391363460852566426784247791293675977684192804862491411199771735872330886368629367742768375133612711761105411876089895175692075738905077003239978487460787675746613336445708909380684960781760356541017468436339180220130032148105)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [126832664879801548590384787257422644631971817619767315151609016510820774482837862545996386,763342680589802409060406276466012302924415681868217025,126832664879801548590384787257422644631971817619767315151609016510820774482853256245656295,4679299418448537592410877206219749774648645257855876641920493759690594660887976264766785044806501192001764305,4679299418448537592405903427450375052712596090560104480127535213547515242098238807757632112945547021991918564,5821775841025858552421412738285396774834198439921703706994783205404977689335638905859294050676791311246490997715887652130736142427779319892389595818587198700543]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 27128354735354761958777773635710215731255136187978741346320040403188061436325899347619856999623524824073226638190107999070404529782070066111060783720097972061771390384877498043657193669377811286395272985443696539580266991909615733191224439161245748530626336612183144670430962458179563844875473406654305913819407641597623616143382785100286695305682439596404285409566572375393613092696953446308558182463333193441011142859638420929427627324917141095266493576204624947762273213187633623280950548462714214431086841074912265030806972385771056666151804315170253485283641448279621887235935783556179257804391340698885526920382046858238297370949438586863405723294524319703944554487654750252456942653746564364837225528500552294752534099103587259053740795791805844027191690550370389222684611944218321963605954526901824915910194293622117771109473531197991011283924511551055877978540635275977853403437583604620873676875278828394174391244104758033727940929389273860087458190140067632173504650440685522134706576115255203374279567979400529609146863010372220684030920029294824450327881081098257991738433688122940651559167340388495663531879682501664537351872805711318385466656911045128231775360049731269634069352380215532848075943779841238826953505838115485082247639522988442022177335736067287989526614088420354493031372582530775473176286536309578035927439298434595706518101047642609924349810088471168346713854046726817693894150825863399612201138725382884341986976175671478292517932136595514946376397819189258832376784143378296447742829538282249206379834518962830092162027056760989225645726798503577962774709661457224678680055199957068674802023933585429225151991324271751035454876817783671946377537502750748375310356970833019830486784058921404722465204930692037768235562645866098471070099122095358865046062110052406181387674511393628779370222401614527066999603979895127082462138556745055804256383281493106966666771753985807898689928993718312714451228895523525317001709880225090149536804468097684641119668319354442368589240245830363305091404101930047559865603581525631829127209323742004569836506955174463500018662585409198539874621657672485740372453863878568284412025396300776359014152942813391661268560894853840592673241994841604658478220054176964688014073232902777883401985329720683314617176898918802243148071413274818982282564806945134957370323540984735068092092228788693081818378988845873011436545879044212097424052152418826480606394424588506980078188178707951390777259968252981580293143514200240271601492343092842587659014964244029510742528807820518393309478595455541933924199277748038469645196565202677945307133964533519003590437866413238392981132868695290284625868716483318342399399660338731849624144356763577846549854085457080944143979234701112595141153286731446069451972898182249513904040708963476543636072)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1889953984019183346485864926225219059714690310893343071440928933026389972299660423]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 136 s22 15360 (Replay.Compact.unpack 136 15360 644838030479140552171412205698293728791457068683335006254579529225338620804681985382457070433161114725284595629981875999155047613502889626829775522994656730450962959238974138410687990712353209553697570230428270808834892269590823308110667865025878406052399424000711055410577517404931859571215445485421050171623628520331225340878691274910958943340801479449989268947334476006551471841739331797159146554657279127903322602843139106042326705175153002531312161004073068513953251350145239950136593959552207100463105598674896678354123705486626808838300879325378453472960498079036264915623766210403180356741427523216784276757126711628614024442703224130818899815961800601633091263845349648574516237479744576897956137476827928942140720380118217124875572)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 61518081371053252258943792282379054234954105277548127031630293220472689786888 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))) 15495
  rw [show get s23 15495 = 61518081371053252258943792282379054234954105277548127031630293220472689786888 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 61518081371053252258943792282379054234954105277548127031630293220472689786888)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b36 : f 36 = true)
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
    (b120 : f 120 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = true) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 256 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 61518081371053252258943792282379054234954105277548127031630293220472689786888 < 2^256 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 256, (61518081371053252258943792282379054234954105277548127031630293220472689786888 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=45 ∨ z.val=73 ∨ z.val=77 ∨ z.val=99 ∨ z.val=121 ∨ z.val=123 ∨ z.val=125 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=225 ∨ z.val=227 ∨ z.val=241 ∨ z.val=251 ∨ z.val=255 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b36,b38,b49,b60,b61,b62,b65,b76,b77,b86,b91,b112,b113,b120,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1.H4 := by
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
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j8.mpr trivial)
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
  have b120 : total t p u 120 = true := by
    have eq : total t p u 120 = true ↔ (∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 55 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 55 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
