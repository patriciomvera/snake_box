import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4309253) (leaf 4342021)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 18143619719177) (.fork (leaf 48933166587913) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831885) (leaf 44531361898509)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 23, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 79715733987341) (leaf 79716807745551)) (.fork (leaf 79716807745545) (leaf 79717881618449))) (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))))) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 24, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4276501) (leaf 4342037)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 31339772583959) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85216110813211) (leaf 85216110829595)))) (.fork (.fork (leaf 85218258313243) (leaf 85216110796811)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 77] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4374811)) (.fork (leaf 18143888236565) (leaf 51129505521691))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4325661)) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 708149458509379421723259224078) (leaf 18144022437905)))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 713101823203087120943374598160)) (.fork (leaf 70925010083873) (.fork (leaf 4227361) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (leaf 34638307647527)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 95111044505643)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 51] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 96210421899279)) (.fork (leaf 96214716899343) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (leaf 31339772813363) (leaf 33538661834773)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 10] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 66528305684533) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 65424633258007))))) (.fork (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)))) (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813337) (leaf 66524279136309)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 70926620696633) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 34638576148527) (.fork (leaf 34638307647519) (leaf 35738356260897))))) (.fork (.fork (.fork (leaf 70922862583869) (leaf 70922862567457)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4358465) (leaf 4374849)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 802244386511814693860875452420)))) (.fork (.fork (leaf 44535388905541) (leaf 48933972287557)) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4391237)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (.fork (leaf 4260167) (leaf 4391239))))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342091)))) (.fork (.fork (leaf 51132458688581) (leaf 51132458639373)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093))))) (.fork (.fork (.fork (leaf 4391245) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 61029271330891) (leaf 61029271330887)) (.fork (leaf 52232104501263) (.fork (leaf 61028197523471) (leaf 827006209981051255051862458382)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 62129856716879) (.fork (leaf 44535523156041) (leaf 53331750412365))))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 44535523123217)))) (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62127843418129))) (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4325715)) (.fork (leaf 4391251) (.fork (leaf 64327672045637) (leaf 51132995510293)))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4325717) (leaf 65427317907479)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 43 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65426780905495) (leaf 846815668756404478836625424406)) (.fork (leaf 846815667870933741150711365654) (leaf 846786653651262990050518417430))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 53332287348809) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 52233044189211))) (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 51133398294605) (leaf 68725718605901)))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 861672762837914890463374573596)) (.fork (leaf 70926889394269) (.fork (leaf 4227421) (leaf 4292957))))) (.fork (.fork (.fork (leaf 4342109) (leaf 53332690034767)) (.fork (leaf 53332690001999) (.fork (leaf 53332689936415) (leaf 52232909938767)))) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 866625127531766708720460480542)) (.fork (leaf 4260191) (.fork (leaf 4391263) (leaf 871577492225609515379708264480)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39, 63, 15, 111] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801482793059) (leaf 124801751228515)))) (.fork (.fork (leaf 124802288099427) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328209031237) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4358501) (leaf 4391269)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 56631493189671)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4391271) (leaf 62129454243913)))) (.fork (.fork (leaf 66527500755017) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926621089897) (leaf 67627415068771)) (.fork (leaf 61030076801099) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 62129856929871) (leaf 62129856929839))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 62129856700463) (.fork (leaf 61030076637231) (leaf 61029808201775)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 906244044492244896076461097006) (leaf 906244044492249402425136169006)) (.fork (leaf 4260207) (leaf 4292975))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 65428660183123)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 64329148440629) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 921101138278638931019851006004) (leaf 70926889590901)))) (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 66528440377399) (.fork (leaf 66528440279095) (leaf 66528440148023)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65428660084791) (leaf 70926621139049)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [57, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137996964618299) (leaf 137996964552795))) (.fork (.fork (leaf 137996964552763) (leaf 70926889607261)) (.fork (leaf 68727732084829) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4358525)) (.fork (leaf 4235779) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 950815326183454880137059500096))) (.fork (.fork (leaf 950815326183454880137596371008) (leaf 4227457)) (.fork (leaf 4358529) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56, 48, 32, 128] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 48, 32, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109412615250051) (.fork (leaf 92918464454791) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 970605442699177659059233914888) (.fork (leaf 128106594902153) (leaf 4456841)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999)))) (.fork (.fork (leaf 79724190736521) (leaf 88520417992841)) (.fork (leaf 114908697043081) (.fork (leaf 114909770817677) (leaf 114909770817673)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 104] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 80, 104] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4522389) (leaf 1005262323854377006304043515926)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 90, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4522391)) (.fork (leaf 102814874558491) (leaf 120409073868827))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 121506840682651) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)))) (.fork (.fork (leaf 4538781) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 87421577519247) (leaf 105014032031895)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 93, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [93, 109, 13] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1030033818471898054197563752480) (leaf 141302345244833)) (.fork (leaf 4424097) (.fork (leaf 4538785) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 101716168335497) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 101716168319113) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4473257) (leaf 102816082665643)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [92, 68, 116] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4407723) (leaf 4489643))) (.fork (.fork (leaf 4506027) (leaf 4555179)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130303738880045)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 85 [87, 81, 93, 69, 117, 21] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 20 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4440493) (leaf 4489645))) (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 105015105904807) (.fork (leaf 131403384971431) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 105015105904687)) (.fork (leaf 131403384971407) (.fork (leaf 105015105872015) (leaf 131404458746023)))) (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 131404458745903) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 132503030833297) (leaf 133603213615283)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 106115288703145) (leaf 105015911276699))) (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 102816351084699) (.fork (leaf 138001260044443) (leaf 106115557187757))))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 103915996946589)))) (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405487) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 85, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 85, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (leaf 4522431))) (.fork (.fork (leaf 4555199) (leaf 4571583)) (.fork (leaf 106115691389089) (.fork (leaf 141300197744801) (leaf 141300197728441))))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4522433) (.fork (leaf 4571585) (leaf 4596271)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 117111747322053))) (.fork (.fork (leaf 112713432342661) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 121510330736837) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4538821) (leaf 4587973)) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 4456903) (leaf 120410416455883)))) (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 114912858317003) (leaf 4407755)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [100, 97, 103, 115, 67, 35] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (leaf 4587979))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 131406606491851)) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4489679) (leaf 123709085573325))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))) (.fork (.fork (leaf 132506252353737) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 120410953392339) (leaf 119311441764563)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 134704738771141) (leaf 1158778375661147563935220793428)) (.fork (leaf 123709890961621) (leaf 1163737994057486516208356474966))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 123710025179351) (.fork (leaf 123709622509781) (leaf 123709622509769))))) (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 139103053766869) (.fork (leaf 139103053766861) (leaf 123709890928845)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 106 [108, 98, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 123710025195735))))) (.fork (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (.fork (leaf 123710025097375) (leaf 122610245099727)))) (.fork (.fork (leaf 1183547452611514839355532492894) (leaf 4538847)) (.fork (leaf 123710025113761) (.fork (leaf 123709890961569) (leaf 123709890896033)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141302345474209) (leaf 123709622460577)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 129208120270947)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 131407277777123) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 132506789388457)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440598833875863278780520) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 131407411962027) (leaf 138004481728715)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 129207851638955) (leaf 132507057873069)) (.fork (leaf 139104127639725) (leaf 130307900154029))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4506095)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588015) (leaf 141303419363561)) (.fork (leaf 141303419347177) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 138005018599603)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483601589) (leaf 139104664461525))) (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4522485)) (.fork (leaf 1242968575382764907675556167798) (.fork (leaf 4473335) (leaf 4497955)))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163771)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189))) (.fork (.fork (leaf 4465183) (leaf 4522493)) (.fork (leaf 4588029) (.fork (leaf 4432411) (leaf 141304224686305))))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303419248833) (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277469824)))) (.fork (.fork (leaf 4489729) (leaf 4555265)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1368103) (leaf 1400875))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 5 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 13 (by decide)),(Wedge.Fifth.gone h fit 14 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),⟨(Wedge.Fifth.gone h fit 36 (by decide)),(Wedge.Fifth.gone h fit 37 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 96216998600721)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 44 (by decide)),(Wedge.Fifth.gone h fit 45 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 46 (by decide)),⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 52 (by decide)),⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 61 (by decide)),⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 22 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 99517546799151)) (.fork (leaf 117110135758901) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 12885426187)) (.fork (leaf 14227767307) (.fork (leaf 15033171979) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))) (.fork (.fork (leaf 139647641436176) (leaf 17046855806)) (.fork (leaf 139648178307096) (.fork (leaf 12080021539) (leaf 12080930868)))))) :=
  ⟨⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 22 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),(jointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩,⟨(jointC h 4 0 41 0 (by decide)),⟨(jointC h 4 0 47 0 (by decide)),(jointC h 4 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 4 0 62 0 (by decide)),(jointC h 4 1 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 62 0 (by decide)),(jointC h 8 1 62 0 (by decide))⟩,⟨(jointC h 11 0 62 0 (by decide)),⟨(jointC h 16 0 25 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 14227767331) (leaf 14362001443))) (.fork (.fork (leaf 15033172003) (leaf 16107044899)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 16912769148))))) (.fork (.fork (.fork (leaf 17046683683) (leaf 17046986878)) (.fork (leaf 105564793733166) (.fork (leaf 136351119769646) (leaf 139649654702126)))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 12885450816)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩,⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 0 42 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 47 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩,⟨(jointC h 16 0 59 0 (by decide)),⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 62 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩,⟨(jointC h 22 0 31 0 (by decide)),⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 25 0 62 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087801408) (leaf 136352327729216)) (.fork (leaf 139650862661696) (leaf 14227767363))) (.fork (.fork (leaf 16913031292) (leaf 17046683715)) (.fork (leaf 17047249022) (.fork (leaf 139651667968076) (leaf 123159127523406))))) (.fork (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 139651802185806) (leaf 123159530176596))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 131955757547606)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 59 0 (by decide))⟩,⟨(jointC h 31 0 62 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 32 0 62 0 (by decide))⟩,⟨(jointC h 32 1 62 0 (by decide)),⟨(jointC h 37 0 62 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 38 0 62 0 (by decide)),(jointC h 41 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 41 0 62 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136353804124246) (leaf 139652339056726)) (.fork (leaf 136354475212896) (leaf 139653010145376))) (.fork (.fork (leaf 136355548954736) (leaf 139654083887216)) (.fork (leaf 139654620758136) (.fork (leaf 139654889193596) (leaf 2236427))))) (.fork (.fork (.fork (leaf 2301963) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2695179)))) (.fork (.fork (leaf 2727947) (leaf 2891787)) (.fork (leaf 3022859) (.fork (leaf 3088395) (leaf 3285131)))))) :=
  ⟨⟨⟨⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 62 0 (by decide))⟩,⟨(jointC h 47 0 59 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩⟩,⟨⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 62 0 (by decide))⟩,⟨(jointC h 59 0 62 0 (by decide)),⟨(jointC h 61 0 62 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 0 22 0 (by decide))⟩,⟨(endpointC h 4 0 25 0 (by decide)),⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 37 0 (by decide)),(endpointC h 4 0 47 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3514507) (leaf 3530891)) (.fork (leaf 3580043) (leaf 3940491))) (.fork (.fork (leaf 4071563) (leaf 24764350480)) (.fork (leaf 2236451) (.fork (leaf 2301987) (leaf 2482211))))) (.fork (.fork (.fork (leaf 2531363) (leaf 2547747)) (.fork (leaf 2629667) (.fork (leaf 2695203) (leaf 2727971)))) (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3088419) (.fork (leaf 3481763) (leaf 3514531)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 21 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩,⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 16 0 7 0 (by decide)),⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 25 0 (by decide)),(endpointC h 16 0 26 0 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 0 35 0 (by decide)),(endpointC h 16 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩,⟨(endpointC h 16 0 59 0 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3792931) (leaf 3940515))) (.fork (.fork (leaf 4071587) (leaf 24764596270)) (.fork (leaf 24764645428) (.fork (leaf 33354580020) (leaf 18859163712))))) (.fork (.fork (.fork (leaf 22348824640) (leaf 23691001920)) (.fork (leaf 24764743744) (.fork (leaf 25301614656) (leaf 34159984704)))) (.fork (.fork (leaf 2236483) (leaf 2302019)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 0 38 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 22 0 55 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 7 0 (by decide)),(endpointC h 32 0 11 0 (by decide))⟩,⟨(endpointC h 32 0 22 0 (by decide)),⟨(endpointC h 32 0 25 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2695235) (leaf 2728003)) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3088451) (leaf 3530947)) (.fork (leaf 3580099) (.fork (leaf 3776707) (leaf 3940547))))) (.fork (.fork (.fork (leaf 4071619) (leaf 23691116622)) (.fork (leaf 24764858446) (.fork (leaf 18322456660) (leaf 24764907604)))) (.fork (.fork (leaf 25301778516) (leaf 33354842196)) (.fork (leaf 34160148564) (.fork (leaf 18322473046) (leaf 24764923990)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 37 0 (by decide))⟩,⟨(endpointC h 32 0 47 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 25 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩,⟨(endpointC h 38 0 55 0 (by decide)),⟨(endpointC h 41 0 7 0 (by decide)),(endpointC h 41 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 59 0 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 61 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 18322554976) (leaf 24765005920)) (.fork (leaf 25301876832) (leaf 34160246880))) (.fork (.fork (leaf 18859556976) (leaf 32281329776)) (.fork (leaf 18859622520) (.fork (leaf 20201799800) (leaf 20336017528))))) (.fork (.fork (.fork (leaf 20738670712) (leaf 23691460728)) (.fork (leaf 24765202552) (.fork (leaf 31073435768) (leaf 32281395320)))) (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 18322784380) (.fork (leaf 18859655292) (leaf 20336050300)))))) :=
  ⟨⟨⟨⟨(endpointC h 47 0 7 0 (by decide)),(endpointC h 47 0 55 0 (by decide))⟩,⟨(endpointC h 47 0 59 0 (by decide)),(endpointC h 47 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 47 1 (by decide))⟩,⟨(endpointC h 59 0 11 0 (by decide)),⟨(endpointC h 59 0 21 0 (by decide)),(endpointC h 59 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 47 0 (by decide))⟩,⟨(endpointC h 59 0 55 0 (by decide)),⟨(endpointC h 59 0 38 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 11 0 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20738703484) (leaf 24765235324)) (.fork (leaf 25302106236) (leaf 17517494398))) (.fork (.fork (leaf 18322800766) (leaf 18859671678)) (.fork (leaf 19128107134) (.fork (leaf 19262324862) (leaf 20336066686))))) (.fork (.fork (.fork (leaf 20738719870) (leaf 20872937598)) (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 22349332606)))) (.fork (.fork (leaf 22483550334) (leaf 22886203518)) (.fork (leaf 23020421246) (.fork (leaf 23691509886) (leaf 23959945342)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 25 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 62 0 1 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 7 0 (by decide)),(endpointC h 62 0 11 0 (by decide))⟩,⟨(endpointC h 62 0 13 0 (by decide)),⟨(endpointC h 62 0 14 0 (by decide)),(endpointC h 62 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 25 0 (by decide)),(endpointC h 62 0 26 0 (by decide))⟩,⟨(endpointC h 62 0 31 0 (by decide)),⟨(endpointC h 62 0 35 0 (by decide)),(endpointC h 62 0 37 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 38 0 (by decide)),(endpointC h 62 0 41 0 (by decide))⟩,⟨(endpointC h 62 0 42 0 (by decide)),⟨(endpointC h 62 0 47 0 (by decide)),(endpointC h 62 0 49 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24094163070) (leaf 24765251710)) (.fork (leaf 25302122622) (leaf 25570558078))) (.fork (.fork (leaf 26912735358) (leaf 27718041726)) (.fork (leaf 28523348094) (.fork (leaf 28791783550) (leaf 28926001278))))) (.fork (.fork (.fork (leaf 29328654462) (leaf 30133960830)) (.fork (leaf 30939267198) (.fork (leaf 31073484926) (leaf 31476138110)))) (.fork (.fork (leaf 31610355838) (leaf 32281444478)) (.fork (leaf 32549879934) (.fork (leaf 33355186302) (leaf 34160492670)))))) :=
  ⟨⟨⟨⟨(endpointC h 62 0 50 0 (by decide)),(endpointC h 62 0 55 0 (by decide))⟩,⟨(endpointC h 62 0 59 0 (by decide)),(endpointC h 62 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 7 1 (by decide)),(endpointC h 62 0 13 1 (by decide))⟩,⟨(endpointC h 62 0 19 1 (by decide)),⟨(endpointC h 62 0 21 1 (by decide)),(endpointC h 62 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 25 1 (by decide)),(endpointC h 62 0 31 1 (by decide))⟩,⟨(endpointC h 62 0 37 1 (by decide)),⟨(endpointC h 62 0 38 1 (by decide)),(endpointC h 62 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 42 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩,⟨(endpointC h 62 0 49 1 (by decide)),⟨(endpointC h 62 0 55 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 638797008801739530532833755139)) (.fork (leaf 4210947) (leaf 4243715))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4374787)) (.fork (leaf 4399639) (leaf 37934560485379))) (.fork (.fork (leaf 643768717489364360317315907589) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4309253) (leaf 4342021)))))) (.fork (.fork (.fork (.fork (leaf 4374789) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 13745036271623) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 13745036271621) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40133852274697)) (.fork (leaf 18143619719177) (.fork (leaf 48933166587913) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 43433863536647) (leaf 43433863667727))))) (.fork (.fork (.fork (leaf 668530540958600925356459376646) (leaf 668530540958528860065840054278)) (.fork (leaf 668530539777937239348428750854) (.fork (leaf 44535522664463) (leaf 61028197326863)))) (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831885) (leaf 44531361898509)))))) (.fork (.fork (.fork (.fork (leaf 79715733987341) (leaf 79716807745551)) (.fork (leaf 79716807745545) (leaf 79717881618449))) (.fork (.fork (leaf 79720029102097) (leaf 673482905652448238364382035976)) (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))))) (.fork (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4227345) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4374801) (.fork (leaf 15944596496389) (leaf 29139004497941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4276501) (leaf 4342037)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 31339772583959) (.fork (leaf 693292364427837485998026162184) (leaf 693292364427837485998026178568)))))) (.fork (.fork (.fork (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)) (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048))) (.fork (.fork (leaf 35737953378329) (leaf 53332286906393)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4374809) (.fork (leaf 85216110813211) (leaf 85216110829595)))) (.fork (.fork (leaf 85218258313243) (leaf 85216110796811)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 4210971) (leaf 4292891))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325659) (leaf 4374811)) (.fork (leaf 18143888236565) (leaf 51129505521691))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4325661)) (.fork (leaf 18144022454287) (.fork (leaf 34636831121435) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 708149458509379421723259224078) (leaf 18144022437905)))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 18143888220177) (.fork (leaf 35736342732825) (leaf 53328528777241)))))) (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53328528744465) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 713101823203087120943374598160)) (.fork (leaf 70925010083873) (.fork (leaf 4227361) (leaf 54428308889603))))) (.fork (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (leaf 34638307647527)) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 95111044505643))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95110776053797) (leaf 95111849812011)) (.fork (leaf 95110776053773) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))))) (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071168557) (leaf 95115071037453))) (.fork (.fork (leaf 742796666782183246296282071052) (leaf 96210421899279)) (.fork (leaf 96214716899343) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)))))) (.fork (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 4210991) (leaf 4358447)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 62125695688749))))) (.fork (.fork (.fork (leaf 35737416605713) (leaf 62126769446957)) (.fork (leaf 62125695672337) (.fork (leaf 32439284441139) (leaf 63225610018867)))) (.fork (.fork (leaf 31339772813363) (leaf 33538661834773)) (.fork (leaf 29140480991253) (.fork (leaf 64324987412501) (leaf 762625470141591779518863147028))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732))) (.fork (.fork (leaf 66528305684533) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 65424633258007))))) (.fork (.fork (.fork (leaf 65425170161687) (leaf 65424633159703)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 767577834835439091427274276886)))) (.fork (.fork (leaf 35738356228151) (leaf 66528439902263)) (.fork (leaf 35737953558581) (.fork (leaf 31339772813337) (leaf 66524279136309)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 66524279136281) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 66524279119897)) (.fork (leaf 66524816023577) (.fork (leaf 70926620696633) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 35738222026797) (.fork (leaf 33539064504365) (leaf 68723570860077)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723570745373) (leaf 35738356244535)) (.fork (leaf 35738356244527) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 35738356146207)) (.fork (leaf 34638576148527) (.fork (leaf 34638307647519) (leaf 35738356260897))))) (.fork (.fork (.fork (leaf 70922862583869) (leaf 70922862567457)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4358465) (leaf 4374849)))))) (.fork (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 54431396159491) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 802244386511814693860875452420)))) (.fork (.fork (leaf 44535388905541) (leaf 48933972287557)) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4391237))))))) (.fork (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719))) (.fork (.fork (leaf 47833655336967) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (.fork (leaf 4260167) (leaf 4391239))))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57729259986953) (.fork (leaf 57729259970569) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115899473287231209766920) (.fork (leaf 812149115309177476872504115208) (leaf 812149115899509319876720771140)))))) (.fork (.fork (.fork (.fork (leaf 66527500640329) (leaf 4227401)) (.fork (leaf 4260169) (leaf 4276553))) (.fork (.fork (leaf 4342089) (leaf 4391241)) (.fork (leaf 50033081294923) (.fork (leaf 58829174317131) (leaf 817101480593356630685620125706))))) (.fork (.fork (.fork (leaf 44535523156043) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4342091)))) (.fork (.fork (leaf 51132458688581) (leaf 51132458639373)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116)) (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4309325) (leaf 4342093))))) (.fork (.fork (.fork (leaf 4391245) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 61029271330891) (leaf 61029271330887)) (.fork (leaf 52232104501263) (.fork (leaf 61028197523471) (leaf 827006209981051255051862458382)))))) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)) (.fork (leaf 827006209980988204657079271438) (leaf 827006209390692394298373619726))) (.fork (.fork (leaf 827006209981051255601953849414) (leaf 53332689952847)) (.fork (leaf 62129856716879) (.fork (leaf 44535523156041) (leaf 53331750412365))))) (.fork (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 53331750412361) (.fork (leaf 62127843434569) (leaf 44535523123217)))) (.fork (.fork (leaf 62128917192783) (leaf 53331750412305)) (.fork (leaf 62127843434513) (.fork (leaf 53331750395977) (leaf 62127843418185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535388905489) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62127843418129))) (.fork (.fork (leaf 62128917192777) (leaf 53331750363153)) (.fork (leaf 62127843385361) (.fork (leaf 62128917192721) (leaf 836910939368709853920291733522))))) (.fork (.fork (.fork (leaf 836910939368709852820780105746) (leaf 4325715)) (.fork (leaf 4391251) (.fork (leaf 64327672045637) (leaf 51132995510293)))) (.fork (.fork (leaf 841863304062557166928214392852) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507588) (.fork (leaf 4325717) (leaf 65427317907479)))))) (.fork (.fork (.fork (.fork (leaf 65426780905495) (leaf 846815668756404478836625424406)) (.fork (leaf 846815667870933741150711365654) (leaf 846786653651262990050518417430))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 53332287348809) (leaf 53332287348761))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426882073) (.fork (leaf 53332287332425) (leaf 66526963769429)))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526963769417)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332287234073) (leaf 66526963769369)) (.fork (leaf 66526426767385) (leaf 52233044189211))) (.fork (.fork (leaf 51133398212635) (leaf 67626206978075)) (.fork (leaf 52232909840411) (.fork (leaf 67626341195803) (leaf 67626072629275))))) (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 68725987057755) (.fork (leaf 51133398294605) (leaf 68725718605901)))) (.fork (.fork (leaf 53332555767885) (leaf 68725987057749)) (.fork (leaf 53332555767837) (.fork (leaf 68725987057741) (leaf 53332555702301)))))) (.fork (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 861672762837914890463374573596)) (.fork (leaf 70926889394269) (.fork (leaf 4227421) (leaf 4292957))))) (.fork (.fork (.fork (leaf 4342109) (leaf 53332690034767)) (.fork (leaf 53332690001999) (.fork (leaf 53332689936415) (leaf 52232909938767)))) (.fork (.fork (leaf 866625127531762202371785605150) (leaf 866625127531766708720460480542)) (.fork (leaf 4260191) (.fork (leaf 4391263) (leaf 871577492225609515379708264480))))))) (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479219892256) (leaf 871577492225609516479488327712)) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))) (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4325729))))) (.fork (.fork (.fork (leaf 4342113) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 124801482793059) (leaf 124801751228515)))) (.fork (.fork (leaf 124802288099427) (leaf 876496006111077417330701516834)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4391267)) (.fork (leaf 64328209031237) (leaf 881482221023039860632889884708))) (.fork (.fork (leaf 4358501) (leaf 4391269)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 56631493189671)) (.fork (leaf 886434585716887172541300916262) (.fork (leaf 4391271) (leaf 62129454243913)))) (.fork (.fork (leaf 66527500755017) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926621089897) (leaf 67627415068771)) (.fork (leaf 61030076801099) (leaf 67627146567755))) (.fork (.fork (leaf 62129722712109) (leaf 59930564993069)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 62129856929871) (leaf 62129856929839))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 62129856700463) (.fork (leaf 61030076637231) (leaf 61029808201775)))))) (.fork (.fork (.fork (.fork (leaf 906244044492244896076461097006) (leaf 906244044492249402425136169006)) (.fork (leaf 4260207) (leaf 4292975))) (.fork (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112)) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))) (.fork (.fork (leaf 4334095) (leaf 4358513)) (.fork (leaf 4391281) (.fork (leaf 65428794531939) (leaf 67627817787491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 65428660183123)) (.fork (leaf 66528306159701) (leaf 66528306159669))) (.fork (.fork (leaf 64329148440629) (leaf 68727597867109)) (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329169461) (.fork (leaf 921101138278638931019851006004) (leaf 70926889590901)))) (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 66528440377399) (.fork (leaf 66528440279095) (leaf 66528440148023)))))) (.fork (.fork (.fork (.fork (leaf 65428660084791) (leaf 70926621139049)) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))) (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4358521) (.fork (leaf 4391289) (leaf 68727732068443)))) (.fork (.fork (leaf 68727732068411) (leaf 137997098901619)) (.fork (leaf 68727732002907) (.fork (leaf 68727732002875) (leaf 137997098901611)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997098901595) (leaf 137997098901563)) (.fork (leaf 137996964618299) (leaf 137996964552795))) (.fork (.fork (leaf 137996964552763) (leaf 70926889607261)) (.fork (leaf 68727732084829) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4358525)) (.fork (leaf 4235779) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089889)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 950815326183454880137059500096))) (.fork (.fork (leaf 950815326183454880137596371008) (leaf 4227457)) (.fork (leaf 4358529) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (.fork (leaf 4505987) (leaf 4538755)))) (.fork (.fork (leaf 4571523) (leaf 77524764762243)) (.fork (leaf 108311090339971) (.fork (leaf 108311895646339) (leaf 960700713901814876047806603268))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 91818415939715) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109412615250051) (.fork (leaf 92918464454791) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 110512261177481)) (.fork (leaf 970605442699177659059233914888) (.fork (leaf 128106594902153) (leaf 4456841)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 112711552966797))) (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 114912857825423)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4505999)))) (.fork (.fork (leaf 79724190736521) (leaf 88520417992841)) (.fork (leaf 114908697043081) (.fork (leaf 114909770817677) (leaf 114909770817673))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)) (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888))) (.fork (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576)) (.fork (leaf 990405230067978467210733617168) (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4571537)) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (.fork (leaf 117110136283269) (leaf 1000319630567095617528907464724)) (.fork (leaf 134704470073493) (.fork (leaf 4522389) (leaf 1005262323854377006304043515926)))))) (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4522391)) (.fork (leaf 102814874558491) (leaf 120409073868827))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4571547)) (.fork (leaf 121506840682651) (.fork (leaf 1020129090227928585098253926428) (leaf 4489629)))) (.fork (.fork (leaf 4538781) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 87421577519247) (leaf 105014032031895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105014032031887) (leaf 122608365592731)) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1030033818471898054197563752480) (leaf 141302345244833)) (.fork (leaf 4424097) (.fork (leaf 4538785) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 96218610196615) (leaf 127005338443943))) (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 101716168335497) (leaf 128104447402121))))) (.fork (.fork (.fork (leaf 101716168319113) (leaf 128105521160329)) (.fork (leaf 1049843277800734667185862017064) (.fork (leaf 1049843277800734667185996234792) (leaf 1049843277800703140339202981928)))) (.fork (.fork (leaf 1049843277505555235159850156072) (leaf 1049843277800734667185996464168)) (.fork (leaf 1049828770395719859609753681960) (.fork (leaf 4473257) (leaf 102816082665643)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 1054795642494563965795006758954)) (.fork (leaf 4407723) (leaf 4489643))) (.fork (.fork (leaf 4506027) (leaf 4555179)) (.fork (leaf 97318390292525) (.fork (leaf 95119232770093) (leaf 95119232573485))))) (.fork (.fork (.fork (leaf 130303739125805) (leaf 97318390243373)) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645)))) (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130303738880045)))))) (.fork (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4424109)) (.fork (leaf 4440493) (leaf 4489645))) (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 105015105904807) (.fork (leaf 131403384971431) (leaf 105015105904783))))) (.fork (.fork (.fork (leaf 131404458746027) (leaf 105015105904687)) (.fork (leaf 131403384971407) (.fork (leaf 105015105872015) (leaf 131404458746023)))) (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 131404458745903) (.fork (leaf 131403384741935) (leaf 1064700371882245078263190896686))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371882249584611865772078)) (.fork (leaf 1064685864255900868649226977326) (leaf 1064700371882249584611865968782))) (.fork (.fork (leaf 4489647) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 106114751766673) (leaf 132504104607917)))) (.fork (.fork (leaf 132503030833297) (leaf 133603213615283)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668639113206580805684) (leaf 1079557465668652625655670014004)))))) (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 106115288703145) (leaf 105015911276699))) (.fork (.fork (leaf 105015911211163) (leaf 138001528610971)) (.fork (leaf 102816351084699) (.fork (leaf 138001260044443) (leaf 106115557187757))))) (.fork (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 103915996946589)))) (.fork (.fork (leaf 139100905971885) (leaf 139100905906333)) (.fork (leaf 106115691405487) (.fork (leaf 106115691307167) (leaf 1104319288879598739917588643902))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (leaf 4522431))) (.fork (.fork (leaf 4555199) (leaf 4571583)) (.fork (leaf 106115691389089) (.fork (leaf 141300197744801) (leaf 141300197728441))))) (.fork (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (leaf 1109271653573455062324326170688))) (.fork (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264)) (.fork (leaf 4522433) (.fork (leaf 4571585) (leaf 4596271)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 117111747322053))) (.fork (.fork (leaf 112713432342661) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 121510330736837) (leaf 4424133))))) (.fork (.fork (.fork (leaf 4538821) (leaf 4587973)) (.fork (leaf 1124119076506712518494186946630) (.fork (leaf 4456903) (leaf 120410416455883)))) (.fork (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)) (.fork (leaf 1134023806189555049689116655690) (.fork (leaf 114912858317003) (leaf 4407755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4538827) (leaf 4587979))) (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372))))) (.fork (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 131406606491851)) (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 131406606491791)))) (.fork (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350)) (.fork (leaf 1143928535577249675705230409806) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)))))) (.fork (.fork (.fork (.fork (leaf 123710025113807) (leaf 132507191877839)) (.fork (leaf 4489679) (leaf 123709085573325))) (.fork (.fork (leaf 132505178595533) (leaf 114912858316945)) (.fork (leaf 132506252353743) (.fork (leaf 123709085573265) (leaf 132505178595473))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089)))) (.fork (.fork (leaf 132506252353737) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 120410953392339) (leaf 119311441764563)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134704738771141) (leaf 1158778375661147563935220793428)) (.fork (leaf 123709890961621) (leaf 1163737994057486516208356474966))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163737994057491022557568221270)) (.fork (leaf 123710025179351) (.fork (leaf 123709622509781) (leaf 123709622509769))))) (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245001371) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407790235) (leaf 123709890977997)) (.fork (leaf 139103053766869) (.fork (leaf 139103053766861) (leaf 123709890928845)))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 123710025195735))))) (.fork (.fork (.fork (leaf 123710025195727) (leaf 123710025162959)) (.fork (leaf 123710025162911) (.fork (leaf 123710025097375) (leaf 122610245099727)))) (.fork (.fork (leaf 1183547452611514839355532492894) (leaf 4538847)) (.fork (leaf 123710025113761) (.fork (leaf 123709890961569) (leaf 123709890896033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141302345474209) (leaf 123709622460577)) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952))) (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (.fork (leaf 1188499817268455153417691201632) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 129208120270947)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4588003)) (.fork (leaf 134705812644067) (leaf 1198399711211152762293703704676))) (.fork (.fork (leaf 131407277777123) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526567) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 132506789388457)) (.fork (leaf 132506789159081) (.fork (leaf 1208304440598833875863278780520) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (leaf 138004750229731)) (.fork (leaf 131407411962059) (.fork (leaf 131407411962027) (leaf 138004481728715)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129207851638955) (leaf 132507057873069)) (.fork (leaf 139104127639725) (leaf 130307900154029))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 132507192090831) (leaf 132507192090799)) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (.fork (leaf 132507191861423) (leaf 1223161534422098876556561989742)) (.fork (leaf 4456943) (.fork (leaf 4489711) (leaf 4506095)))))) (.fork (.fork (.fork (.fork (leaf 4588015) (leaf 141303419363561)) (.fork (leaf 141303419347177) (leaf 1228113899115946189564484649072))) (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4530727)))) (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (.fork (leaf 134706483716275) (leaf 138005018599603))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483601589) (leaf 139104664461525))) (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983604852))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4522485)) (.fork (leaf 1242968575382764907675556167798) (.fork (leaf 4473335) (leaf 4497955)))) (.fork (.fork (leaf 139105067229403) (leaf 139105067229371)) (.fork (leaf 139105067229307) (.fork (leaf 139105067163867) (leaf 139105067163771)))))) (.fork (.fork (.fork (.fork (leaf 139105067032699) (leaf 139105066770555)) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189))) (.fork (.fork (leaf 4465183) (leaf 4522493)) (.fork (leaf 4588029) (.fork (leaf 4432411) (leaf 141304224686305))))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303419248833) (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277469824)))) (.fork (.fork (leaf 4489729) (leaf 4555265)) (.fork (leaf 1089541) (.fork (leaf 1105927) (leaf 1122313)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 1171471)) (.fork (leaf 1220629) (leaf 1237015))) (.fork (.fork (leaf 1286173) (leaf 1302559)) (.fork (leaf 1318945) (.fork (leaf 1368103) (leaf 1400875))))) (.fork (.fork (.fork (leaf 1515577) (leaf 1531963)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))) (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (.fork (leaf 1663051) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 1712209)) (.fork (leaf 1728595) (leaf 1777753))) (.fork (.fork (leaf 1794139) (leaf 1810525)) (.fork (leaf 1826911) (.fork (leaf 1843297) (leaf 1876069))))) (.fork (.fork (.fork (leaf 1892455) (leaf 1908841)) (.fork (leaf 1925227) (.fork (leaf 1957999) (leaf 1974385)))) (.fork (.fork (leaf 2007157) (leaf 2023543)) (.fork (leaf 2072701) (.fork (leaf 2105473) (leaf 96216998600721))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 99517546799151)) (.fork (leaf 117110135758901) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 12885426187)) (.fork (leaf 14227767307) (.fork (leaf 15033171979) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 16644137080)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))) (.fork (.fork (leaf 139647641436176) (leaf 17046855806)) (.fork (leaf 139648178307096) (.fork (leaf 12080021539) (leaf 12080930868)))))) (.fork (.fork (.fork (.fork (leaf 12885426211) (leaf 12886237248)) (.fork (leaf 14227767331) (leaf 14362001443))) (.fork (.fork (leaf 15033172003) (leaf 16107044899)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 16912769148))))) (.fork (.fork (.fork (leaf 17046683683) (leaf 17046986878)) (.fork (leaf 105564793733166) (.fork (leaf 136351119769646) (leaf 139649654702126)))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 12885450816))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087801408) (leaf 136352327729216)) (.fork (leaf 139650862661696) (leaf 14227767363))) (.fork (.fork (leaf 16913031292) (leaf 17046683715)) (.fork (leaf 17047249022) (.fork (leaf 139651667968076) (leaf 123159127523406))))) (.fork (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 139651802185806) (leaf 123159530176596))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 131955757547606)))))) (.fork (.fork (.fork (.fork (leaf 136353804124246) (leaf 139652339056726)) (.fork (leaf 136354475212896) (leaf 139653010145376))) (.fork (.fork (leaf 136355548954736) (leaf 139654083887216)) (.fork (leaf 139654620758136) (.fork (leaf 139654889193596) (leaf 2236427))))) (.fork (.fork (.fork (leaf 2301963) (leaf 2482187)) (.fork (leaf 2531339) (.fork (leaf 2629643) (leaf 2695179)))) (.fork (.fork (leaf 2727947) (leaf 2891787)) (.fork (leaf 3022859) (.fork (leaf 3088395) (leaf 3285131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3514507) (leaf 3530891)) (.fork (leaf 3580043) (leaf 3940491))) (.fork (.fork (leaf 4071563) (leaf 24764350480)) (.fork (leaf 2236451) (.fork (leaf 2301987) (leaf 2482211))))) (.fork (.fork (.fork (leaf 2531363) (leaf 2547747)) (.fork (leaf 2629667) (.fork (leaf 2695203) (leaf 2727971)))) (.fork (.fork (leaf 2891811) (leaf 3022883)) (.fork (leaf 3088419) (.fork (leaf 3481763) (leaf 3514531)))))) (.fork (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3792931) (leaf 3940515))) (.fork (.fork (leaf 4071587) (leaf 24764596270)) (.fork (leaf 24764645428) (.fork (leaf 33354580020) (leaf 18859163712))))) (.fork (.fork (.fork (leaf 22348824640) (leaf 23691001920)) (.fork (leaf 24764743744) (.fork (leaf 25301614656) (leaf 34159984704)))) (.fork (.fork (leaf 2236483) (leaf 2302019)) (.fork (leaf 2482243) (.fork (leaf 2531395) (leaf 2629699)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2695235) (leaf 2728003)) (.fork (leaf 2891843) (leaf 3022915))) (.fork (.fork (leaf 3088451) (leaf 3530947)) (.fork (leaf 3580099) (.fork (leaf 3776707) (leaf 3940547))))) (.fork (.fork (.fork (leaf 4071619) (leaf 23691116622)) (.fork (leaf 24764858446) (.fork (leaf 18322456660) (leaf 24764907604)))) (.fork (.fork (leaf 25301778516) (leaf 33354842196)) (.fork (leaf 34160148564) (.fork (leaf 18322473046) (leaf 24764923990)))))) (.fork (.fork (.fork (.fork (leaf 18322554976) (leaf 24765005920)) (.fork (leaf 25301876832) (leaf 34160246880))) (.fork (.fork (leaf 18859556976) (leaf 32281329776)) (.fork (leaf 18859622520) (.fork (leaf 20201799800) (leaf 20336017528))))) (.fork (.fork (.fork (leaf 20738670712) (leaf 23691460728)) (.fork (leaf 24765202552) (.fork (leaf 31073435768) (leaf 32281395320)))) (.fork (.fork (leaf 33355137144) (leaf 34160443512)) (.fork (leaf 18322784380) (.fork (leaf 18859655292) (leaf 20336050300))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20738703484) (leaf 24765235324)) (.fork (leaf 25302106236) (leaf 17517494398))) (.fork (.fork (leaf 18322800766) (leaf 18859671678)) (.fork (leaf 19128107134) (.fork (leaf 19262324862) (leaf 20336066686))))) (.fork (.fork (.fork (leaf 20738719870) (leaf 20872937598)) (.fork (leaf 21544026238) (.fork (leaf 22080897150) (leaf 22349332606)))) (.fork (.fork (leaf 22483550334) (leaf 22886203518)) (.fork (leaf 23020421246) (.fork (leaf 23691509886) (leaf 23959945342)))))) (.fork (.fork (.fork (.fork (leaf 24094163070) (leaf 24765251710)) (.fork (leaf 25302122622) (leaf 25570558078))) (.fork (.fork (leaf 26912735358) (leaf 27718041726)) (.fork (leaf 28523348094) (.fork (leaf 28791783550) (leaf 28926001278))))) (.fork (.fork (.fork (leaf 29328654462) (leaf 30133960830)) (.fork (leaf 30939267198) (.fork (leaf 31073484926) (leaf 31476138110)))) (.fork (.fork (leaf 31610355838) (leaf 32281444478)) (.fork (leaf 32549879934) (.fork (leaf 33355186302) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [307103758846492568336764928,307104351286022947008974849,43893531317140859200334999466348547,29856974738307892275596510602104837,29856945013238511299420266272559110,36348583872420101510567642270797836,337644439144631823594504201035474407439,26611551472501694385986224773140497,186104251986542214890497141950568992786,186104251986539797038821883895200616467,204715715923834479875035254791665913878,26611551468874179003327384360587287,180786690887054981592196098807461842968,22717804197570936019325552790081562,2795589178279578608743152335584827031729545696354209435678,43567507215594198805125342282715168,227315350190570389196951895310477332514,42512821916204311943080085215842339,180786690887057399296261342489443831845,252573765106100831984798803976665862184,180786690887057399296261375476134842410,32886730854116157514563312765433374896712696565807,4496476306026850073976747790387,40161567950068951842328705229721655,2177945403340812686520137377560824216293432,36754123136655471211105567013670971,38944762046103104174287087970193470,22068687851214777970012097658523714,204715716399240931661029344854877540420,13738239170499473369203402596375472641592135749,43567269502090665129625028923592776,4753999269073820604872522731593,233962301535226727747133575536386150475,180786691055414826935007800800579948622,22717804196366732980586532435136592,180786691055417244786286724495748370514,3169205089899514502266808701011,34400878286054996355003299541553238,140940972119,3644650234838908657026756776026,2439314167801031911181859215795346656301149,281815159004971260743622292214492958816,3644650234838908665822849798241,337644682622678749505226878858565652583,24989711405599679413259709092335721,42269670743487100654289191162679405,139865002097,3347527697054309484932488564852,142013272183,3644632100508856551023087980666,310731423982984743921651835,3288099320137791868688260272253,3288099321908733349556975439998,30507200271690417960916900147597440,3268289863133344097525284802689,26854801702185222375792807223038083,329668097554835392535778668967513034886,233962301564951795799709967101868380296,2206991148294064896001969964121238533673771585601999573130,39674790119581311752153971198857356,3169281252668872079474821173390,25962752021863400093065534578921619,25962752094399687139706233443356820,3624840776063483376198047174806,265862232723678548598829126245079847064,25962722379003041012121119165550750,3169205088866370713557492830367,26936109646286007343011323707789473,186104252075671479867369263687937560741,43162096766047774152942870219264166,186104251986539797038821883895201075367,43242750948432238402841872903016618,180786690857339584946068513693184037035,1807715528375983369304425462182405211590830,285803329997958015855437189731939979441,30830530399284353119650688324735156,41216362200273177273388948142854327,29856945013239396743135804331036861,25962722349988821341376621411569857,244597423605431250413191978365706735814,265862395022569459364472591800288678087,32454242362093741088905258800255178,2341300877963929563555027474510490168103115,22717804197572706780649241734025421,25962752089563983969351706162401490,760349891013496714025773096096321950924712764856275157,4912455596463784758257670164695,148459851992,25962682735907564155164629111148762,29856945013238511299404873109770461,4437082994599965164110731022558,36348465030176330186136438178844896,760341120219373510069379499691123885335545539798700258,180786691213871151963536491380830638307,2341300881777161219535163002771723456516324,149533593829,244597423605431251003163465779297947879,25962752089563983807211123655053545,7405832655303098032860190200639126858159774909499028279535,4952060006904763897976056320241,41657524977320113908159717963498964063937754140917,122047429718497046194311240301905140033911867412730,3961659608259324773984574607613,42594189297145527381072347183255807,35374632025900666463176820036079873,32778889669976225331238991000703234,4912455596463820795857493037315,244587769029903480873579303445681705222,29856974723800339286011030179057929,370210605675735188022168430346980233482,44542568424457712653901311507501324,957920064979232636976704988630423006101575012922626319,212692057454248473050364196373801210129,23447356888771741744569669006987542,41945152189828673927506035142103319,372204367044940739490769006057225261338,1807715528375983369304425462184607456071966,38133366589275718217158620500136224,32941148910537959254101271706013985,3424329589804749168920475707445030308054542324329608958339328795054372,4555904682500627811459051950373,40242687689799242288995239051301160,149534249257,364893693692595524530553202105858855212,1376997623410690678515672364753467167166164705389056305,30830530399284353119650679734309171,305741587804222453912633502745214980405,92814275324935894278573482738268549312776205439288,2373977959347879584934389398718513078210876,26611551472501694331934218119287101,4476666848432088471460024291647,29856974723799453788243500499112256,244591987771101040273507575079801098561,1383005856507937219655295756560047774142849795557298502,2674044785497858175912212894023,233962301564917944991317048545599983945,24502874146735860711267074377716042,760345504724263732682749371539756632200796480254185806,5031294213457524220588436394319,3486193907448872446047302979920,220668398984582678007402633110841856339,220668398984575424452448907742681633108,30507200263227051563690982521868631,1481023850745307100354381416260042962178393,1101580559825538042718301262144090851154053824177017180,26936099741556029352577140663914848,92815524264693592649948533304910950019669862322533,277164646208504581633241119148331700582,383589347423446207465509247090290748215618569991364627249096826631995402752361,265862475865002157194043504385235358059,249914984625692740376979467476850610540,38944454997077333451023074685096301,25962752089563983933327306921513327,760336735714396183146175939685324353617021030931829107,92815791775625346882015995341785819236508169605492,180786690887057403723516010550748516725,1807715528375983369304425462182401990365559,362235237938739197499084771006273753465,134470283181828374355261384539073572209962262991226,32453915510862602248077773164024188,34401264537855543892709526683783551,42837340469862738669863241236418949,43486615319706200879726026239840646,364229079932416571308440481596694270347,366887535923986403054248095717254959500,44461359499843887198057040104984975,45110396607160740651623352146137489,45110475893359959425771834543509908,45434994447018386152554990564086165,138791063958,138790015383,138791981464,41944676733798531495709248820711833,41944914447302065171209562179834266,139867361691,139865788829,139867099550,42269195287456958222492404841288095,145238233504,145238626721,359576781709455861038937973864737477026,359576781947169365753277156885713064355,43893452030941640426186517068976548,362235237701025692784745587985298166182,140937695656,140937826729,140939399594,140940841387,42593713841115384949275560861864364,142011306414,142013206959,142014452144,42918232394773811676058716882440625,143087669682,143085310387,143086883252,143085048245,143085179319,143086948792,143087014329,143087538618,144159052219,144158790076,144160362942,147384930751,147384996288,147387093441,147387552194,148457951683,148461097412,148461031877,148457886150,367552149684165356276360816226419544519,44867086978116139380684467528077768,44867007691916920606535985130705353,149532217802,149533397452,370210605913448692736507613367955821005,150607008206,150605435343,150606942674,372869061667305019767976044467540922835,372869061905018524482315227488516510164,42269848960903835281478738002481621,42594367514562262008261894023057878,42918886068220688735045050043634135,43243404621879115461828206064210392,43567923175537542188611362084786649,168822665824880815809187060275447239130,42837994143311386508185462827782619,168824612936231784131209582632728138204,168824775195511031491360113047024112093,164834008103592057617981470024741032414,43163225779453746131677400647471583,43487744333112172858460556668047840,168830454270226657116809349881002070497,43487764142570948211683791339721186,168830616529505904476959880295298044387,45515668438861625791706024665813476,44461220852975272587126889360789989,45191387598706732722388990407086566,168829805847190799716883839808651006439,43812342201985809133755960339599848,44461379309302662587322272380752361,19148456740462739700920832449974762,45110416416619516040888584421904875,19148456740462739700920826275926508,44217990394058842542234905365320173,45516064608692549449367529447625198,168831103921424778598484417481879261679,168831753433968778648032147968334369264,25963197756440607443559670334099953,40242836246231619887554211526119922,26936753373896771997326899487871475,37159692081219635016118158491750900,5031294213900534324130001359349,26936753365434291260024493385880054,3644646608061341711345616720375,37159692081219339868212979138925048,3644646609242095408873055228409,26936753373896771997313700248064506,4555910727129671834804542804475,32291636424574613711617968346075644,3169281252668908119266956415485,3169281252668872081673844429310,2852329912262680086762054226431]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 27379841913069647617146453224340235160012121170957854322257198458365063616365502816972310895952244239023232019009398427975974441307026137996914364598200424027660889759648950550680961380072509829234800080321910565067922811903025906043596411101023933430635721696112711847126378120899775987094116547931116415305357616931917600944911715447424072164147316778192189854829261513102669781123359814118207826493050973801123687585456292127226004814175886202460948105745687341534967400866614129702302498444929171333805667649018555759444580205338127413300444286531824131740514962842948816230503602660673570100370141121748708537230963184097001722422172770914586399475868397476182429599962881449305294606561381148669036954863169738695833616052790191680659664899841900391658553159697995215753244692513039858798316979333458151177135663425191761005472230606297633033038912575064665460535620569438504917791426595727523902023074443176466245473552357769071833875002270232535717800231386224162021753115598022913645680008877249932127598962234791214285118070430425332902104102831501017705582992220989915257386175426000096719591144622572420323979857706465339545721193430402247854207618179886747915001044325924257683023680452002611678995915015329515302908008947069750108123599506661644301796834575737052361887266034105854331953218655621104456333805681498093174165719682733107156010622837844991445240842877732459347202313537644638194304931673178044374269189817176008391957162406174237261713420538087828368021823857323211627988613608006967455942241883919768473210509207549311467444362401894219116180201184300325591475817426987382491455101508012063971519258696291909850266359300292540188461434796683517907454484677756979599646321748176220387322417513250606922287726001739625787791867583066966033207629615098436632607130856450883024468257304919006092451986920177737611566230691048534079830748902317070394795952918503778674182662189448538596721019666817561450120517971351069021050545952360150821066981909671338960336974338261492423672125372866308113460242514190034366326754781401351908329395283127683622868339027128481670671382392273310829648700636923083448683842616522191601474136188654708762383583103320399633276358105317690309103880816115824686758383945760781234374487825431415444276409995226228958667250010734783057312568676178656015651147612574080609452272887579822245781950224680109872505860169894886691572306438017953564524876730232895242638572884538692310839738028498282397555033237160286892503298386952499937658240164121490802225565635077572978359059735004877188950560179930257762930416008605343991405167542329051932922291507279134350685701695357012039560898934764098886454915375901593164362324917969979361892086221311448262572287785372167639126930403701666703905872260646295553589867094779328195269405982845689426809791083819500161862632085148768120846875319113965435034105120789351224001080036489986612795077953982834626526296054176868229601292271521159189653811110301373955011817561184666872585364051104622783919291308946536065256336969090056398578418251907098793334078041911980445584827398135283707932098287877325844996934201115165015040189384894057715082520648769537829652435776691118717053015207176547392908745953068100376583135983583241628365954690252476387546617541386204532657141181409078014165539890592901844834324212400057213776627572573823410107550980477806333108028350452615578996362111451094932764839550790587472092608918692381550313107416206870973930014597733112408682696764322869522146484536349783934822425003347947898906512206976120322858999080225200355585579035954519575146260302176043042329973656741410946333221810373051219357007051894554099841715457350904859287745698023533063000864837001256237017324064762538093989971110671318428455779981705737323797578220146091981304326405877671503288880465460646147522895941819787578431559799112269188107569365996587090226167916352887261032658308941201981856386970304725865403771662456461094049182368074899081105625006056972209266520525118470609858507282084592279923319219486077594570462131516077463466985112231674914012191048742730537097375848908505814784203192735142259456519787588021886825984165534)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [4437086614293784211702045217280,4437010451524426632295009489409,4437086614293820249297304687106,30830500683885788332523516058833411,3486193907448908483642562449924,5070913132336882697304813867525,5070913132336882697309109883398,3763492480381300689683561189896,3466384448821147227393929187849,3486156430305742534773857849866,3486193907448908483642564022795,3486193907448908474844321944076,3644650234838872628229737812493,3486193907448908483640414966286,3624840776211147409582806471183,4417277155518394959670354579984,2674044787859293618926168248849,4753961791930654664802058637843,4753999269073784576075503768084,4912455596463784758257938600469,3307908780684068547398021354006,3307908778618033211142551573016,3466384448673483194015612342810,2733473164185317259833700913691,3248480404358026903089242706460,3248480404358026903088705835549,3446574989898129970780940669470,3347527697054273456135469601311,41216362200272439403626001102967328,5031297842006212819711761977889,4575694797429831507103957062178,4575714142308998702820923478563,3288099321908733349558586053156,3288099321908679299764377227813,4555904681762703998716461060647,4555904683533645479585176228392,215350837716757361802056450171237143081,4753999269073820613670764810794,4753999269073820613670763237931,4575714142308998702819847901740,4753999269073820613668615754286,3803107770711970567276613079599,3803107770711970549684427035184,4912455596463820795851050586673,4912437462133768681051288769074,4892646137688395506226247963187,4971874301531059630702224675380,4833217762395335503453115126325,4120135273887592216790255014455,4734189810446059357422129975864,3684259480983130226464554357305,4437086614293820240499064181306,4437086614293820249297305211451,4437086614293820249295157203516,3169281252668908119269104423485,3644650234838908665829293298238,3307908780684086572791647113792,3307908780684086572792722690625,2674006099871630507778622296642,4555904683533591429792578015811,4555904683533645479586786841156,3248480404358026903089244672582,3248461060364195340917863092807,3248480403177309174984658391624,3248480404357900795702069695049,220665883688486002845391156710414389834,40242687689799242252902669551702603,25962722379003041012127721604518477,37321971167507623768632019378082382,220668399459958907385740074008964403791,41216391921713714539212265485668944,26936277996459205673996728802873937,220665883688486002845391156707193164370,26936278003712760627722096963097171,28559851261624356414445016544875092,28558900523671823896985485186175573,28559851265248772581947881634042455,760336735714396183146176058533612754111600567121285721,16414829489969283978913743081716961672618578522,116933601584033242607104381085009596091044570010203,168823957093254055133703095283208956804547094123100,265862475865004575045682733644121641566,26611551472501989533895802172478049,26611551472501989515868194491077218,26936753373896771997313703469290084,220660853759855111717377115745044271719,249914984625692740376979467482219418216,26936753373896771997313699174060651,2983764622806425916698300376969265524183662,249914984625687902164655577960015368815,28558900489820572638091760171455088,30830530399283615249872336041448050,37321812696675042628810070742700660,372203474579307724337596985681841820278,3479275619725248328983523385117586881175982712,244591987919657472651178308204752179833,38944762012251852933385782236811898,18912333322331181515754800965945748105815396989,29856974733472188510733840984478334,41216362199064251453774318968148607,38944762012252443301271329315492480,26611719851690145441419647567270529,249914984625687902164655582358061945474,1341079759840499971006083916684386130050996685400183427,2874788520043643710325391624171279861748356,5516526806482755459275999810183,24442999813296436505318398341138542799347356296,1017796326450756385323303527610906519970856638473638539,40242836246231324721562065900442254,25962752094399687247816819930993295,25962752094407951443202838046872208,3961659608259324773984574411409,2983764625646537728249396515536126483567251,106066052055253374378616006709090222466923001871917217854329493,3424329589804553009491244873540470740817804855769896495523575317336728,1677031144686099795064038543006562897466010,25962752094399687139712835882324636,3644650234838800511252675728031,26773880095735248403402004212552352,92815479592420474368017054508258833668031429677731,92815613369661100180999679143036698266698789098148,26936109645077081523396694264648359,3054543353178632075597302829902662729667242,5620408538847735341439116704470729969573630636,204715715834672574343773432228915319469,26611551471292768548348385963545263,174443973988401363246565036099699655027577094983116954663274222256,3288099320875715681430851162801,28558900489821163132080306577183410,32453885830526723783090145503744692,37322139533397595678552304642298551,34238985495089327422093531833012920,37159860451945310204367207345001146,760344775445457603152831351211162691139635781748855484,3010987210212751952273990880151396398600894,28558900523671823842948886727496384,3005542694857550762757587873009091034944194,8190464362528176557455750599091874611837627333051259392708,25962752021863400093087530986476232,32453905642403350847595833979310793,265862476172013705378482625205320028874,751327671079381300143742187551609514912241527158018764,5715926698199603072784978719195170321350348924670300194933739407807183,281815159173344405303593612030386639568,1481023850745019875295676635358312045744849,3666789717468756055520180534594975302442822852179804280407148453794521,2308634438760962176933665933857890873119450,92815345891389804112379482192337837721043246977755,4575714142308980684023291908829,11329965592705742302116361449866802615818326751,265862395022569459364706778965074809569,37321971167507623768772758745551586,16414829489969283978913743081716961676645405412,36348613616830967416983647238525670,38944762046103104048166506657518312,29856905399157254167244872430818025,212690516020829156466243086382749717226,5467043063247482092334091997932,249914984625687903935543013434178900717,41216391921713714629284258033079022,41216391921714895220887385137386224,134470283546630348015702813886870229444198434116340,40242836246231619437187652528804598,107672989922924603427946649144337168615704443799778809363174138,337644682622688423272516633379289797371,180786690877146625427060645501893612284,8632008733586200182221908076269739626214034242293094159106,27098388734991847698855393933857540,4912455596463820727671933408007,3248480404210543035688134415112,22068687851214777970012093631697673,3248480403915305045320213467915,40242836246230734317731287641002765,38944762012251852897356984680977166,341258444614200919313745958197302217302307576102359825,7405832655303098032860191580090586048660726147649689096978,40242836246231324307301269463536403,25022819163199818108447028452341847632176419604,40242836260739172444787531461333781,26611393006504373730557868005102358,11330096293040006539402480719477573655202960151,38944762012252443247225932884710168,3248480404358008888690196353818,88431287059663199562113333663126607758584455467803,5476929649892202222477537252124,156864157617870762744337563727712850717,5358087406120805716087221326623,397739251164516792961962786,19148842992262549350840910433325859,29939332398731998819752833281168167,446096283949101959950209837,353583896776798888393265819896591225647,26611551472501694385977413647635249,8438462950027488275032746026439475,11683460271360928952060639893885750,26530045435023261973509337843340087,28558870779259482215012583921947448,52093929536524157817660,244591987919657471765212080543328801597,138253991962742876746046859520825103167,760346967697946270602603762683033794519740114804872000,2337505251030925999026462626627,4282233123276535247531950838859133605558686532,244588336937369965121498335071832544070,26449272401930184010181749831209799,236968727547448260767086522290024252662352056466834517009813836620,289791500574969112473386972039515607887,446104400660633770826765136,29938074632308680851132003371258708,180791640716103037802978328794078909270,269408099157023010857464874322448136472502234062623578,337644682622696886934710375181049500507,3644641772358171363418626855773,312388539099351519781270118753117082464,285803329829580036330057194135986017122,36347989618887069809970807240135524,249914984595977342550260228656590525288,269415772397458143863466829732639541073837354066744170,289786957275600186021736869247859725164,200727545634048443732645679314963469166,180786690857339584946068513695331816303,48151651445975493041033368445870987233785998941766830848721755197805958005,10794834846150292915268020629002363708123714422,19914371984280752450276400072592597764486571597561891083544396689228626163215282312058,249914984625692740376979467473628468092,29856974738307892383735677410907006,22068687852419423748623281525494656,186112527843532962585957180180877546370,877110178112268768862136290553232840596446330721768513446757897095,877110178112268768862136290553232840596446330721768528840457556875,186112527843532957715494280982608221068,36348613544293647100473243922862990,506871652715081234902658388511239532956534276449362654537688814480,372203474579310141894088338353777873810,539746387497260025930386816404320520631783422925687570998591853462,186112527843532957715656388578424132503,1149509047865181458787926680737788671331678646420902810,30830530399283615249872344632398747,30507200263227494501776518104748961,41525058314871075358059922068580395766831135372355892914872189515706930087,212690515951494842859704873955001111464,329669314529122173022133540928552866729,1287202962679106736687261877917840783126101621098419114,1524633828094222029504456422040707677819820,37322139546697403061859105378800558,11240925983341441521007394059237973753093755825,353584464743682867896637870471059149746,168093117060717443690197038956795666505882535039923,30507200271690417996945697166496693,3644650234838872628229469377463,206045106139284562441307294615890334650,252563705030939839788697532302248219579,25962752089563983933305310782460860,25963197680277837977869680838185918,186104251956814728986137381747525161919,249914984556359633187161369094332781505,25962682755250377395114879172907970,40242836246231619959664587495084995,269408099157033899893044085076450046244453651451057093,186112527843532957715476266583561868232,37321961263987309521768161523143626,26611551472501694331934220267066315,40242836260739172552926703639761868,26936099727048771907200412662764494,41216391921714895004714603023602639,12489800319747866538884340917679774812030407636,186112527843532957715494258991839089623,4437086614293820233901189403608,354245183993957794326849152608494523354,180789044280397931634582743388680098780,1524633828094221988398912501788263712035807,27098200556015585089220392424805345,22124680539817591831485038769703506774580433890,180786690887050145888953636101090939876,4555904683533627465186666746854,348267877318712142683245419468543038440,1377018815095212671564847581162046186099149934054970345,37322020685109933053746711951348717,3307908780684068547398826660847,40242836246227044608564803598193648,29856826167367962137818615895331826,249914984556357215335558168633002398708,353583896776796470836774495817057768438,212690515951494842859830994535776785399,51026487198542791141874726225649425525028707017680995911308282,87584989752488668911518721575666569273920273285198591325115389,281811994919364948582176132473665360895]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 485367794702260470990785357213733533526372540871653557749493160089840698071179867033106917324948402833139131348427218346580537478312592915905698304131222807438151822558891280077562523995243817528491183046239131678732513082260728018408510702695719364910212280938100106031095330538397272140744725727950440733370351988158195938576358404618953078389502648277305356824608771880154898082931371897630924217866671315404412604236666038357946261746409981278108850793071063413110839911977053304881827738435840920021054302388576392329569805113491478364827466840057168070971177670147781519750941123657436413270994398356447415460863177836644836191420358909336009579256913921691644978930588563248254774360277769793884539132320584853523691825376309826689772711872675137192051154415874455108276272714662304047905106330610233610108118680140520165096314992385480700238996553100552294692046342654420756672227132801938061123431501916634599781928024980810035913980321504006313780128229208465967139798325193005501059594791654114953909996800395994679128228456544400264729664098747116707946920805379574708774741820603083371382934487675558174048138397236765463981346103563888958541391260321520409446655877420680350945563064570307159185204630603775060330954875868179888266631128083077742944037337247663305452088819365781632462316333404698385938058076426833385119766103708335991999718043780585954310103837040310804868136483208632129587141029151576386642740797984252557409172475710249547908743857543516726898094247558514706160846606608916566916284027740928847418172435043875373965853634147191528414951992589161992849985887893501594666447239593027419846022907981485395838282566316799257326134196698454797448683702571556161314673084692852059164003153019447881068099118796051197577460375081933214870888952517131401209763596225868543707825258456076244425632440446087972416201953241159509034085939335999534294862773068225653946512540341220070812602839473485197658564644970310996056217804727204155307136022064279006878360508833698899505918164237503406991374041545196546412385694533131413227864727878066600841971102696631990287428537937017025485911849959328810652702548694212278532761487683697226447299199810399305893938136919797682796612842868704613875617818795548586843290446928849681914853123536794766846991450294775716554432094255022738616412068245328399400477367436730380717916319424443319215242080147869662407306597853792820280944254314457164057640565864335727434473626638392330296472182180750308835243702210230671233920511832299096045224377392964246040126395887754652769711229865544871932921846522474389733475864782291224449579684498806286321388411976539444044180266456534169180775261667448851142555844044571394814200383987605534934441154250722823919432478366035862042634624202191229516201532480803987543568593465310373299748212314632796055485130645721396016249166029097302489928492968367247174255213141308444784038165655063715338831979962072370286549650998950000599198707432288724014043624915061134063725044295334406200190304736058449618065998075462081016250374618625572053745035287692202504162045220827574898084251941899878173187911150901604262231977564160856471103374546595630647365047878518906257269037737416703417448703566985650347276812334290176678782999492408346526786340949451225778352243639670227083733589050420050083074445886092390709010564850589289944763665802787190941491666173445869829416318520708393016645381320381673692521880058641357660198589749671433878215884648373911215635558765422443137820794070584100876482598010209220649557686984582562189951491196466374957704835284552960764943895584884528674366448192203623168640185246384949902195614665732873604046994895523356285603794985188097001896339733582348406271154348293406028453966751304206194036777442130655657160330971177199087955821714479704382863574169342766879354011634863929846783224727228017611417396505922260812726768668002520332207667758053531591770791313687115288264693465620199935767284031049987533678782343592613241497854869468665339899396233043363004242179308967271374154474760162213979766066331066512265312743814273477853247454821714798409285910)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1524633828094221988398912519807057046803458,354245183993957793293813470082250150923,1524633828094222000490236751289607484871693,41468604950067456087058,30262246515598703007015945439089683,28558900489821015504066916299674645,87584989752488668911518721575666569273920715682790590113911837,521084514452082658616742948,25962752021862366931282220647486502,249914984625687904230979170984479331367,28234342353513698030934110197617704,1524633828094222029504604518406456083158058,28558900489820572638091759902823467,30507200268063640538101809642476589,29857420400348812579478538015904815,38944762012252738467188707616101424,75533640960566232948077717130444599469962616627276478637806642,163139021777670713419440025398289541350586731034142597222644241384439744120320125856486459,22068687851210498055109441380160574,249914984625692740376979434488279635007,265862475865002155865823887885035115584,30507200268063640447961637977887809,34401264537855543892709500912964675,28558900523671823842933482558362693,36348613544294975410161736666747975,3486190280671449630956797826121,26286993318060046896767398479762506,92814542933886252825460944645216400648388741108811,6228714463779597514417037719306912500573328946035108549711,180786690877146625427060645504041391184,29856945022911246021895213595137106,38944762031595994230822947792098391,92814542961122135432689149566101228236348061586525,134472424053356799471116692638978624781721787176030,29856974723800044570442618959860831,4912455596463658604682418623586,3169272790188170816862733472868,212690516020814649356425727430185981029,249914984556359634810817154145587041382,3169243775968373949579543352429,40242836246231324739686415571915887,2896650335486922270927977336381814061732976,329669314529129429085700331937922978930,281815889647099267244372945263656178803,25962722349988821341376621411341429,265865153450081387399248813215248290936,51026217428439573146002499201679733773992767201514925554865273,265862475835275876673440246468148991099,11062503686205093260427672151650747025093366908,364229079615470071033267964641146672253,249914984556357215335738345605862003840,30507200268063640285858442892842115,2308629781919687460694900454526919250285705,285803573386873259675482277098955412618,618770381545407408136082154705143548876769102201009860196902343820,4753999269073820598275452966030,3486193907448872446047034545296,351586728002387962581041538487933834386,25962128094038233131441306458690709,249914984556357216664030039499899409558,249914984556353588558279495118852101272,2765985240126282305740597854686854898914458,249914984556357215335576213817837458587,3005542694289365972313261200399108604368029,2814859608156330734713433710568200143475870,218001829662727834746766376423557010591,2814873565942712498890772699196012143678627,3005542694289365978359956351844898689717414,186104251986504738041974677508349727911,265859879686846611030567468710196941992,186104251956814728838563429157848749225,1524633828094221985981060862559005362623658,305743048296170241419773709269246284979,2504647053021479994405300922963166128116916,265862476172035466043487901105787507895,4536115777825355249546074100920,54455112777958980424889,27422946905149826026989546490664122,37159692092101738334143883918808251,19148456740462739592814643741037756,1426203646406363384273394832573,21905774882800077508576728058008767,21905457970150020451226353882207424,36835133924360283479665662222243009,36672854840491326993900825301062850,26936753379942138965160792841163972,26936753379942138965160789619938503,4437010451524300507314308256970,3169277634155644652601455580363,4437086614293658086721343984844,4912451969686361943163406816461,3644632100508784434046025897166,5159836853209985630387390551247,186112527843532957715494280982608614608,186112527843532957715494280982071350481,186112527843532957715494258991838794962,186112527843532952992695430557966013651,186112527843532957715440237787079775444,3486190283032686928783437370581,3486193907448854431648526537943,30507200268063640285865039963526360,32453915507237153225034192329905369,5268813058533514346204580943066,5308427139790646515001352918235,5199430377267353556949168985308,5229169955971864506967905408224,5427395123654208079483262866657,5318272621038750063339484910820,3486190280671323510374143104233,92815791955315706860669404624393701683093110199530,25962752094399687139728229582410988,30507200268063640285884827950683373,34400957528725801118401359754040559,29856905399157844589160423312758000,30507200263227199299770959759447281,1524633828094222000489941603380030085534962,265862475855098636879760462186579236083,20609344901607516924808611812545780,20608176083081965570449878471054581,20608176141121031749943739532055798,20608176143539178537082575817741559,20608176112099727232273299628496120,20609107159080908168564921851647225,20608176114517874019412135914181882,92815524346369336078700886024534292327392979391739,92815613549338165932336335350618446767886352454908,180786690887050145741343654714395563261,1524633828094221985981060880573403872105726,265862476172011286936547585587996529919,180786690877146625427060645501893743873,16414829489969284127477428128339126327112668418,163706025371154781616953599482190788302644208735496,41657524977319448158416254658033963592196535981321,116932263533857536659232071598319016421005533418762,112692759038186976157081186305158818958779754252025966721766667,904032306555553959089378686600246694100966922827076877,5715926698199603072784978719195170321593817071703854685060356520547599,1676260544721728074391595157167801099542558120644515088,447606166683197760683615782468577704922341420401486074406953391379,48552154674371923907861,528338069369770433664980246,55635704398676391728407,330041766593454182076880152,27422946905149825990960749471700249,26773830569670458164952863059580187,43893452080509369971880380652950812,44867007741484650152229848714679581,3644641772358171295239509677342,44461359499843887198057044671304991,45110396607160740651623356712457504,1383058422690816199048398107151565886264610,3169281252668782003083959244067,10794834846150292915268020629002363706244437284,1604372926958157698836743419768482128931013011853153575,107068475715638961001730801335310707952879008748827105365693736,107068475715638961001730801335310707952879008748842499065353513,618771587533817818135916025468414958817227061183837236127427728682,2430953611362396539340380868236401094297677196968004233141626540062892783187367211,2504647051642345467199405551235258953110828,26611363294734209913816903898600751,10691898220659393054867096208283352070195634029800959120688,8141592122286250270573137435448665654352448260348659733810,37159692092102476203906832300873011,28558593473437274946095822220039477,26773880087272767395863820668867894,43486654931369753568252011012920632,36348613582981044467807019990553913,26936159162678652884555691091957051,26611551472500956498200064340235580,29856905399157844589200000361731393,249914984625687903788257317617523234115,307104498373771494882153799,12489800319747866538845650568653212261789373768,1524633828094222029504603941899517848360267,38133128896325399268616717212521804,249914984595977341221968587545823057230,41216362199064251453774320310326609,38944762012252443301253734980392274,26611551490636024402067829469484371,43242770778445114142980012639425876,249914984625687902164601508378623776087,307102727558389216710104408,1524633828094222029502390548783458574144860,30507200271690417996972081419130206,249914984625692740377231636070634526048,1595404420911676969007388216165292910117578776242132321,307098004867506436405859684,244591987919657471765518364900140160358,244591987919657472651088220817162933607,218001829732062149387475325835924346216,307092691088311704374089065,307098594983146421737624938,2896563935017990779398043879188531699062123,106870600178746003567644729227627030779574972110519428736685420,1524633828094222029504604302238072015394160,12489800319747866538846859789620732070316971377,307100366086913007689274738,307102727270154442511881587,307100366303112178082125172,307104498373784689021687157,307104498373648349579842934,307104498445846681106126199,307100366303098983942591864,307100366086776668247430521,307102727774482833986688378,307104498661913910103643515,307102727270018103070037372,307100366086899813549741437,2504647050344152403077079913676192255219070,305743048296184749415052800357401236863,307099480607159876518811008,37159692092101738279995128829875585,307101841790401311341417858,307092691016236518150116739,307092691304484486487872900,305743048296184748529609084819342759301,305743048296184749415160886748458128774,307102137442643678262072711,329669152269852600904850143745189221768,2177975979803427210865569337747048438961545,2700649695394632506617550450498360368829834,305743048345693887619872673240482977163,305743048296176286934423584344235185548,1807748759076165208798209970723389540046221,1376997623990520959993579629821518063485043137806079374,1383005857221571966343347567220305345958320342198261135,2504647053021598837857998139073190502471056,2613538739745701888620100975307372582278545,2765985240126282343222758769305511493244306,2177975976558241685163848217865582537086355,2177975977045039327525606200921858780468628,3005542694857550739783865175578043629311381,2177975977045039327527820152583231652763030,8632008733588430256761035918127953055049999841281783895447,329669314657878821866795643338291025304,2700651025677343301486909396623889470461337,2700651025677343308737807983165050343265690,168831104307700759727837183830066075035,12132988410529487845262913324741374078703900060,2504647053021539416737735754298481785050525,11280538138740613383574370251517545431672831829928357270942,2765985240126282343220987881874435376289183,2504647051561215828795129766816478885451168,305743048296184749267478847767724823969,307072276311779123620624001679806043554,329669314657878817292039203427992343971,11280538138740747198934597176726425476810455157913975920036,2504647052047993665326513511359815847646629,2504647051642345467208851004781336669328806,17841979226549919229089887136296611860237915559,337644520363411592435929861687341356456,2613537409462743494864913507544896819828137,2613538739745701907964389990706762773566890,877104953062514368526490989417488232069459086905283813676106749355,337644682622688423272246417401647568300,12533438077971378875272421178090791512704128432,7441682517603502719160773864876177398387598152645213810182754295289265,28558900523675365833977211120031157,36348613582981044305644446177334710,12176773166748799625150492976980727700895405497,24989711416489013764852949767591355,281815159004974887521045105129060308413,180786691213895330036846605238414874047,21905774922697433659117078279460288,2700649695394573055267944451334757364929985,99393441429340613948591674829854779637900794664387,3288119873500074831258585699781,12947659775042893727939706646110975014851058457615039534534,3054543354720214050135714912057759654876616,30830500683885788332490530710001097,26936278024267008336379222115620298,1595471651057511637145781069908116348316134054427727307,30830500683885788332508126117270990,3169272794910591327533938546128,249914984625687904230979148989682456017,329668097554835392978500526735466337746,30830530399284353119635293014463955,12176773166748799644962375064497673980281460182,2700651025677343301479678218842227146626520,4912451969686127687807693788634,249914984556356007737922104325761045980,29856974723800044570458016686970333,1481023845552534834158399017957915971818974,36348465030176330060011458282919392,29856905399157844156814854253352418,353584464634741726735062828236680893925,101209380326,3941850151993125098955074541033,40242806535669791468611287131788778,25962752021863252519119547878774252,2069001871613459173593639282693170227156461,29856905399157844463046434237224430,32454083870705731396463146419361264,26611551472501989533882590584608241,12489800319747866528963891362259437720214705651,43243523518530599723453031593022964,36186334458006101069687400835159541,102284826102,168818069609390746951877333692490094954163965531640,36348613582981044431769426878961145,186112527932696078223738353070452774394,138253991913213185178547718289151759868,106271652195790848103112103797054892338309045357930221221811711]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 37488782015643199262306464941412516901285631735339997795619472772813385890012193019524744469927385923348708906142211962965000509554901028308754995148637174846942538122342962955717988374970512964955438562853994915041148191653200371429530312054424741629624160995653494962184725315935798449022254111234624074923532127052908355404821879567539125941087018592018529262615522437803702837755559976145498450425528770029008163607882028659316401692273576253052081773324657471395897941853147529996744988590060007758420587047591623162397950338999588648118371204684349995248610810147270194522759390881063389402996531431947456449107295925965154023576883769976146470410917399369424271602413382666836870473809635994274022980322543872508920589585056169648064471939758980035809257130108789750988660547544668539075659013991101177450854747186841163362534285997322930912686118698363918410005793576938100160489080933108307134433995370346848319347735972761379811613093131248751918351619526166613753476564868729730758107341108212812054222658330137818859824461527351482647957219943432707488751584343633042737346371519841621589699206684200005673233891005570522982625858053169136358388570998178356910790714880448066154501983758035760960899228251307611545714089163934710855532661444227474525050241036102308212193711911407676609658506069731964771730833061736747531066895914746362878248187236705222711807554948069414578686072278047000442001921760030061192287348410990872389603254021929600903209402612942700673856664282814669848666745596156755858649995398771553414309741184574513094265650456054895321113935620473490063233342470735729488448410910754179325153676794417570091634010376551206085532278423356904813553382912892736971107703888428622150677368490665911240810243678703773835761163384935404474000070339887721966003169107959532089051615350956229748113241033945176374676081317449369637221434406027684480556045252559617759485221897233838346836618787550175697868435865902397377849889106274994558315860477938001204741583595534324367627735541107542836713510864565069507603801254135724839752006465093566404723353891955052751726209125565877108612375149236702776886863758513118806136748960696622736141239202487940650349052400415257646178490144216498887335916484159883684689979772203162178500818516690396868155178689043437775842497818963174435898254800247585774050148890458183037140071748841607929845547221402871930466492334307730695196586310638378110800425522700187439908983736054782139241443359644535549164234289658768926325035653181175844681640891753658521761953639827071322583953404398549445677573446084301094170495381840539894635285386038642730068908720019567652255285545864543757200211050194454022936362902088885937602361248560320337580806168415567726439813927469416186442013365069882394071274876931761725549960964140682754733852557329236038484212139339512964583193255153307622077918478902589207235407939339305651891261412057960745201998582488435144598001530165962725460014643939065746713378990786206373846806513559000933964084775890550793320530343181415364071505554018397832371259114112472298331940607041528566310148828419577492784479650874817781537867611460014281812323219857594216522420359413818241884150421716185039877741561692897784529082614401737848625909790352248759818869224916453227791700144714274530623743354412769244611640264010715405599669408123990586820371960792346872045490152189393874881811576419027384588905139537017979970958550289132322438698177565804303091886750235073721695148714903036452633494017338189852110627979479669494368249089890869546965197321613381494606255850545612739204287774636111542107868468077972171690293128572958837017309996923882380422511961764140512414223765637306698440276303343617322528256974279670909567576630690535427337641074331739643186813364570804908206603934058367125444781372577679936669732452984577353772790792987921793762301794376401456706464214435976653134547600912128716049087192765647298902627134238856751833715021814244408940341087224704581700682333684996062736145860921115893362410570022724507229416427734400454766874695617452673460212271380905275539706928419807512274164651142067255760241792938273616592937695504007926430213161195895717008737994407754153756202179407199281656878674534330880686281601395722339819743666333123764523695185771530368143515953374274677599633570)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [28558870808275177769400370908370436,1922051727291380289608230757603231918036493,11062487351322253089309488979098320861083538958,26611551472500808888218682208196112,1524633828094221989607838339421689442702866,579284300149198198074461478048365129535534717157441776495084181014,6228819238102832830536411898198665575206750208203872376343,137757858924648918452841193647606237044208738342431,156867321842132405853503949265734342177,51428246235524693650383212898227292883109332210838093115856422,168829806045311986642802978378218903079,20609265654098647177176492921984553,20609265654097761733460954863506986,20609265654098647285262883978876459,20609315163236851997049376003724844,20609265645636166547960479755933229,168831104238376108968440537444916794926,146161493823938812252222616162156327582207719249455,168814769186232260516968782559901693858540381673008,168832483491746767561028375376466155057,1370957967671386056936131691269840238911890657045255731,168831023108737704692656118664849135156,20609265654098499603223903245571637,1370957967805201417163056900149885376535218642663904822,168831509886574236076400662001811330615,168832483372903314863812265352091801144,168831104238376118413894083522633012793,51428246199595868996585319756193242703539845820926966238680647,168831104238376111624879770450149119569,13731926386745347372203652700841824939154397792905476839000,14552446622325196225179130702804634592800764170405157442760142195287407233204732003499105924322912,16458891953818143569227199245614054489710499431,111889290099878255993864241096969106312533151202502296229811816,319035490691580148676971155506516596333,40242836246231324793692236832839282,446097317110909466358945396,1383053771122908542917751762244712368838262,2765985240126282314206768085022545616967287,5546274849882225553863759468152,11330156173430203435535760361032554109858387578,356903071761135192403415331643026675326,249914984625692740376979460881928394368,11083768099240601639078665751108725311426307469060631565960,24086187878816397304644854518898298580720031370,24989711411647997950219589423765133,25151990495518135063633940775212686,20609265638380839625918125818910351,26611719862572986467047950613255827,249914984625692740376979460877095573141,249914984625687902164637499789562123926,38483182627597918267402702398544751003382588339516176256862168434946206204637596330939341482532217540708225095456,48149979876625382393375329019621578645644827290024967311784531072693999416,8043374774775229844765087243477617494296458249702679353146,38133128897534620236136525740054331,5068976845077035566169424080637255342630753818752955314784522795489088,40288013329350044784452,249914984625692740376979460877364008773,16816144928141757048863396921235450420611094343,168832077734516828084224708314531665737,1383058424394796122671637311369066266924883,92816594700449826188394263880296074242195991336791,6228819228602090655581192755294524585740210157376468719449,170161792686515289028049539732460672868,281815159430835933474880638420690147267,11330128942198271233326309417939787672522594246,168829318990122473579828613337288284105,168829156730845644366465221759277995981,20609265654098498594386786967001039,115935236381990385003606542528001824638143675184576910436927290815467972439550455639344912752865482707,186112527843532962585993213375943022548,760353179079904926940006366031689815683892497688238059,44715231907040337172460,8478221264221176669030409918753847140322799377977911480043008307806705702564057268498765633918962,1383072380638922391923341421074865231534068,1383049783763509062842063063901442522257400,12489800319747866538884340917661756007958222841,915002580665220243423894034934439027380830796692867135428943550460,568964344695418171486315240239469758991376562275708698832012451682097157292288611069434552565113414588415]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 93044909262053754322647954060968252961041112569366790615662132814309163065013356061519329264736322168607749388306206285405112151207438913205530924633425737922396126773806586419746893604738572811555560551051305253993419548488472273671533087078909853190430237539644389483016556996639926255204922941858327645417192243387703245195086809435485205316976933029369686465665491528616846836540137614069297034062361106973430748804002866486249299998694479432233802449937309255888149733373719897366283938175638644908756890676451786317924648810026068416143392164959500753392123040721776818007154396590328238099935995128030746788560090459894185343019732560859557279783532252707511168401905138157667376997125318505373547372774715363863639778173265266663577512892267243722482455115619315991094407677939910443191705629572080215389774765687093829430245223932828461929974541766668305613830810993410610304773157865697616528307887189799361797404035664508327701363938868442828975665327926809622996750390360149793040698974231072390682922978725413353771377874277112282735592437949868842841365436422264164895513221591570039949084107711364337926912840083510312822651714722416972490593760571555244104036506345614398055417229936070225246286595486666433188594457597686299539996280312900039131999599132066350312907861973699715081279312305310869129597361509010018771329428620109483666812583641727505399269991861520982657338358249945980647278619858403422545042049275550274657195225722459195677086718590399302163561074194856318453049691834597579957154716262950135886251262303036117933418811606714265474198628941481425979709978568122053816464118397699462283232672369669992518614430833710142067180826395742095484082614508770500367307176761928111708490842150839953961848340796166367917330610921877247739261712908674953240223873999799344949344751763860632103358375930734703362169710229104476433239990896934236122928875729851930187657486590413645979356952861666345483034699794055156922074259597341959207798251796768508683308663143400342077933883112617490293009316661597853712298525486509477338710897784979226346860305022195691649484425436685404140120092176426702769757534029199282769238675626955514463386312209356866635071986978027447255653753991719873981279834029319442647757171056792745451605096201306848403639575202345754123842704471723156109639497983444228838672501510893468825583184025108487720331066973739324979722418798563509758599567465183270367851128461802630156644728868863711466935583563537383576518797232598806451261249192605123345782083269957351401031065094644130242570727153167880191794360904292111733869625909804013332052354652529376030590871586035833266159901844675555710926532334815305875476657187749096521246762565450129711537259380262955525047141092353368046636368706282247143026312064958309304000431758353958214952550276560189238242222972063887422697287307551388720599450848633090494541446910999628929929907417188671420141846384628204859628123634731086288978854129731765852996644987011777960795148154300600815993353000701999476880107669784278235937888271031131595575313733288278371904516318562555570457085056709096721042550122410576439991496744301882676699456848217399515798184657980)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [307072276311779123619615160165481027585,307072276311779123619326819836822525954,38944762012252443265240331392653370,448743820963705234003998494263613200133497691227291818924301335147415562786889,168829319247582568942566453141567707265,1383072380801696651808897502660805841885333,2613538739745701907964389972692364264085658,186112527843532957568442796535563458720,5068976845077035566169424080637255342630724085218142248354870280624302,2439312838572461718459356925024778622867632,1034939119167624105106251210785380525719318540747370429153757339257703832822156939390363998385,44542449573744375997458735486310578,2700651025677343301486909702868664131655859,1393965406985512282702061041808989382645951,18824324433768419273541641257097408,250580085639101382421827855799539734721,45600675622578395650245,1383057094192898005207434021762363069700295,11330128950839308099253568940350823319688485081,446104105512724192085252344,168829156730845644366465221759278291197,16414290442819995826457161944552381760980556055,20608176152003282749927075657324936,134831242885678234715287371766528706132179909974415,1003475098084252786210949589230716093349906397119971033770888704203596461249978256816179135500256087742866,8220468003506198824640100188519206768645233779865389405243649289674440932818777108643677790979614932448942578,8544983077828300698329844414615227511457231939688391933403215209407364801747585687245839061785087]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 168095448601761274875313216050729139026952463257320826294219204889650482123185884000280285872670817886749095778537287445169469945790588469915801343218708342916301401913837243100191409529305539452893397370151295255801012367665113140384491860879107873887933994915053377702374745839980143106914622102134150535811188702560229703544314392092712232850624735158466202524983863850193966622984562084136682124889833674389826377827478611697400736716775682207619904273968042791974689732274087673468769114849214608172561017990119773947932698678052596525093073010524328186661124892614741284835805218160953290802482616812595646752687175863195438235004054221230385889274401905215662856704936760037287718183841759537268976455513202999167659370031640985615610774470581037573944584531264374931133661027213177488032615819674229624897025783481300969364593495331914634793853153344563303689264236156012386429271520186103359505064824921057732736113087085827332660500087707774434388800569143268713985562710062361942618746700158263204790721063451809694068080836040977729782204123902979332975763750310322619088354225446376730667169112422125262434600267200764344599475782939542327353281506306122223479909002768265911726703750208672651930806764503388989339299367357451830149151437443157232571899084274293729594711213085047458660982986578901016368904600106921943723159875364573299359513334269749386602416748609722241518618068974962057241896978652651023627245446120807636486163800940679743194936883937654899758268370497681306632738195573985558038643161096569469221685549798456611365029091227565777184469232170569381867146979216113447245075240179144012279426271763047170794020031273634706934171845779622929090212931368568865742767606588968039353594681059811424989374561251958113289158328533469438566738134323474589904719289805479850560558720797749681361427858649626363258423217996586181049793342286779552466600941322326319607305080871203352156271016669258639546828026467521027077751131352816197381808656866805508353762892454333977225349437549259074077083334413060633096923883310765822437771370991463584007054188603161883240035268125639061795638524209015139650381394157812822503147459521282400272508626074331391703033373959224087473431792404021385220496169719719375014653419340970432016058933831563141236358381928195990969848311007690261657303365205251068405671078341738921355731887966753674078310922345213757283908437274037508900983261063237800006423602907084804461259625423686130424700732051107769013448474371580000460077177694667375862859550976530722673518891481150846918139789322093773143219283535974125327762146973505019770677740769580104330404530138227705187105828706205675522972549936296912047938045970988974040275634896565205352886781310727479358471318881248350303989020548406478410540478791601938707355688474838773048861061156844767544483342073142994924844827965197662385967862001919824257284823047922984401355319453772522367107336934339398880887378808477)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [30507200271690417744706725779118640,4753999269073784573876480514609,3248480404210434936088977513150,2983764625646537625490406682335682154568409,69453588596499879272697118054431434888746250123693750353863147869844244339260332087461615984210713308,37484250250169572950358640015121119,289791500822561956476607513468725762784,2765983910817038040167084886659108264352482,350926332983410195683655685715863608039,206045106079863440555609041424758807273,29856945022911246148011396324301546,11330014615965239826388342536995014070739835632,20609315177740862779378760917064436,20608968437255940721986828655663868,36348613544294532688310568200706813,25962722379003040868005932969007872,170161792686515288585255624369393507074,46824871511657175199108098031611370008338927525800277766164291151144950531,310731423478434250561690373,16415090826825213277970147000060749493430131464,15421727933437339824051155698873901368696575157881801179837502956015221096209254325007,168830779452394766372252842492775635728,92814542933886252825460944646397154398692737751825,835967140690066842693339587155652469989094301820772304196784429842,310731423982984743922178835,353584464723875827563219733036420635413,20608829787971539804516355685751575,2700649696368217847928561936258042662624024,212690515951475500046591039888205814553,46824871511657175199129053772927474809062571696578968409888918019492813597,25111423198109535113332885581654124277511383157483258131880736,3268295909090913988742438034209,44461359549411616743750903688960803,45110396656728470197317215730113316,69453588596499881215447536053056751399340728706149960241866829286049010611344181500400696230093626149,2248356640289046589891889732391,3763488853013203693685460867880,3169281252668854067275066940202,329669314657878820981351927800232549163,2009142084206316353665429595411869469874988,329669152269845346317275137385246890797,329669152269845343660619731597900782383,3248457433439234608620227500849,3486190284213278512100539931442,30507200268063640538033633747442483,2177975979803427210865569445855443152149300,319035328422419143438232021534308178741,29856974723800044570442618154556215,30830530399284352705286530546441016,2069001871613459173593639282677774916885305,3486190284213278512113425324858,30507200263227051725820569107209019,3248500959786183054730361084732,16458891953818143886143477998843836195359791933,30507200268063640447988031626648382,92815479630535421883995664263848895017540053310271,1486422505706640579242003248976725815696192,12132988455730055413624672505803320173254679361,10794834846150292915297037800674564365531323203,112692759038186976157081186305158918002445377819750362874649412,1484768762309636777781486467820033495605395628194274118,307089591692989752648964937,581530805432814117352053578,2060145019191591904061881326411,8478221264221176906182560553351654224757612164062893413938430329728983364366635385924032143661900,2060145019929749903983484869453,181448059778641439907432735099429428046,8632008733588430256761036486154271454918305930319716424527,13144250228509732085025277803941118475626628276869793127248,36224031551856576092675769817607366316847058720691598761213895829276957521,19914431369344569509208987475377141278147794315691234201015550610258165300146844310354,14604483842678171126063670352780117,107668061426243183287501905992086193476790557920085883714902878,4421878881678366561323925612962742702193758389076683844097415449942880,307095494705147545383902049,348930787247542048227791371861170953058,1383072382992711971199065043426845142326117,40242806535669791162333527121763174,426761587546799704031468392,204715715834671364975213941032007900009,220665883638975654828929671084488694634,220665883629064880959728941110247463787,350926333013140101358080030046031256428,12533438077971378964404104006638171305441074030,38944762031595994212804151236107119,26611719850481367213785215750380400,128627755303740464926386303138740735911641366764402,980554908393378670689491458933,21294430418506025786934206514259845263562551551954648928951158,249914984625687902164655582360477866873,40242806535669791468540917581388666,696981374021346674534600306441713573305212,1023782637246374174374468139226923248000974142375566207,1640342681017814567446973799426087845878726476806691717,44461220852977191102573544043223942,341258444614200913996833975057638725687079334980983687,2874788522477691342063081152862347763981192,26936109643867417779956117622102922,8762912169371864912962428359252876,92810974248347523759699649386025763366454081723278,92816014962767690949639326276863819189134733286290,30507200263225427943961124350368660,307089591692989750501415829,30830500683885788242392149883526038,168829156215831155805727833967507708824,220660853759843020688275519579013651353,296438452157295430275826564794497735578,37484279964356260222626800415054748,1069699889406013868998261840799,168827534078627216128399052611515751328,36348613582981044413735236354481058,106066052055253374378616006709414770746860620748134792890227619,28558900523671823896992083329686436,26936278010966315509361283783072677,12489800319747866538845647469474096096317971366,134831242798593198850035110392935510854925107665843,128626952476903349506499982482073733491803029904308,168831023039413062492674823270498180022,310731423766811961807870905,14604573000963122890918333606108097,189999762744103641826122243552342881194195961355203,20609434019986847785215778357648325,200237054465077900601702681940424632160222345305030,3228691499240032483407235750857,20892646864586795759316194190902671780450075600534528195664845,28052080911366402015766694857155308571038797385771969105467717539168623598,250567915559458273633900463311363873780,107068475715638961001768919606626981453791392444477257726139381,38944762046103104174284890556079094,1524633828094221989607838339421686221478904,27098388731364037204317985048861689,253323245952945832698175710114961122818332787265764899002861172474889954761725,3486193907448908474843516640255]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1541651659857837763735634159429930594065258757535727327080956857164453781432011475040470262394539702144315307809596357935509729582196107935180009657944478197334145985986072214978555063829485507733124745324046915197399105243201173619988176843937493160528660905734258617639985386438136698304695969601773465521328322416396652926860536393040222376684710287830302031897281143937040895038202191867963700322821070585476879672687237890887141210886536767377830133252263636659116378388882337027355385262145717686548954626343688208479650018122336250274145510242056368496110337428087141227081261195040744549484439893913531730495324763301367345255343798418993226419633703742792025982334913706568517763831650876982946716013823916182925156297979358353547026753460674530152430078155860594358192122839595855949794727259867435202164485386411510695461438403525182337331341267276525321891421204251794663815660620679649544973930415326263744668276903037103528197767662635876161884307623806807701378959201129372229667102410709133418494985787061478176389768752531887899835054074383002892517577498054137729851729682676362193157140329617944183655374615789212370992285384042118312639796676744223818008867814995446304039632295663039870362859321184547189304959002753929883995246381219834803737703716609767734810833458494435738645353233238592004235603379346750048189561630144864770248602841549126336401553663416879198380306719171148173381825915352568097240771335270800404365911660011058313465212744145448664729664862289730491248863143747860226617778944319166375635463207452098379039483057099391464976024724834238795864852357553064857258860883829689635497294228919375839069194522940321015309655016628475492576396506550986814029081521709802980773491266884953747134382729426068969117138741150023182144962099860951916431885490218926730874072575947821841790219763312783208389278299140246670789799950651269166299306159001764323263710881775896117310556980744255316763787037079555965158017966655442890204063438892064264069624476266066061302934754396222920503975873209120136822472480725172666906542880006523492361725929118013182908541574170757335632306826292592633031590613216784950947117220683938715070387436510126768655249918615489644446275485037915670920304941937048557737121320280886819988656526986649024102180105323005097247175411030892678805924743669491791835673485738122515435652631279358449060608664906809728570594634106897558081590827882881468932242715587900416651235682019366114734813382446114737769914234722289092573401896440078394408600661968947473026396840357159477327034772397671020224139027835464943823900303871967515687995751019855558425688745583806857854047970368369276448760702398837373290976386250418363857016055198713782168553769936152956262213812731427313186958603739390921686362615188426288642293658504373760481894192722396849047365462280747036915045131643269887739251604783962738180474118121180632732746088464416365574785363105348185807975527135254550927802396343402990755012105486281749103451091818910879638227638234343718019657234048715215580099537673765594486534110963763580769758448535338878583521434539526970019756418810920979203501154438244409552311106545764172771323721452499936985039300234946575501594735047289705222758514134258780155733055313752684571089019340839525461831270243920432809806052342590148770289562778144289170303540585809984988175890696030985317559466447027455531756656994484865911918351633205533672394375122229021980670808524563340944106164123497799020)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [28558870808275177769406969051880453,43162116570670403235581058788498439,12947516120026046677077149256520357755266402762425876421640,212697087759231280634977676483300465674,40242836260739172444785331632643088,3307908780684068553995091123224,3248480403915251002112605723673,121318374137635441846346189523385607780664565603358,16950374045804965079883689620322243449762257956,4753999269073784576075235335219,38133366592903086007874649097706552,27098388731364037204315770187914297,249914984625687904231195290985202228285,26611719848063515574542745813032011,28558900523671824005096066573966413,249914984625687902164637537175642807374,290370052970161854091564477485846026588871671232437328,2499202532879194306150363759719572530666577,27586176753566502289896292148354138,26936753373896624423361109497650268,340967589768467038818284675020812655711,43243325460215934144655076149271658,249914984556353588558279499516629261420,25963197756447100751516811624717427,116933601584033242607243033996187017525720796601469,2613537408164639568461338201887023626067074,229800991229193787160269971343458751559345267681778848105330563933368486337669,43486684641930696417378608591903883,26611719851690145459447255248673932,13438537292441905089547990239140008821910504450502154099854,26611551471292030678585439728966799,353584464723875827563219691251489119376,220665883688493256400344882080453663889,253323245952945832698175731069971688077245471232904339927200022491494455811218,225985959965222831388090661004582362260,8386827329246926990115176850288596221169148675954168667286,1677031148742571843706129654745170036006039,5268819102129108300886286179480,855727453299151705431290333532192108031511412372274419098173152412,329669314529122175530890734953051888799,3307912409379988781548408609955,26936258217225494326579274665303205,1922029796976808777469407530100312333360299,252563705030939839641123597313348869294,2613538739745701888620100128507497334316208,29856905399157844463046439606852787,3268310416200443119517873314997,26611551483380846044780974320131255,999835197529377226767916344217205277752262917137767613,3248500954916242623680628399295,249914984625687902017081598982059957441,8190464362528176557455750599359285377244566338729427442882,310731423766811961808788675,353595011656118440685056017081438379204,204715716399240931513455381263373737162,249914984556359634515380985599364963533,10397712948859085519284512883167426612877940753313593302227,2700649695394602796056607601371762789850324,26936109651122743585088175274859733,394444855951225673554066809784070497396873774333276964599618509773569204559062,307095643360067401065307356,29856945013238511299404872841338077,2515536087546064879812092440171549861223646,307100366303098983944166626,307102727774482833988263139,194748527886597060954438363504550474099199276326117,30507200398628219406319912185797865,1307705524235362103491457352333503247477071118604857828405319833853167,212690515951475500046591039888205585648,249914984556359633187377541878862585074,32373003811553373743090387130621171,3169277632975053031883506982133,3169263123504034410500541160694,5069029512873023438293376467925055342785037702155197004027428132691197,249914984556356006409756594790616243454,16415156161040230005624036133578964738950733057,168830211346811929573527469523460070658,2177975978505551085985093275964985951395080,2765985240126193174057769307307064041020681,168830211693496802726498384847711902986,310731423478581585657077003,38944732301691795527985714074492174,2765983910086821791344114866786136993176847,307102136325647616044309777,2765983910086871308945686191925140410735890,22658940189436509576118584636645058338415615252,319035328303557555524547226686250687765,8478221264221176906182560553351654223552335047137446318587259434332154615642600280810631863573782,307100366302907668382489879,1595389806252153703421801825166832420255186735115377944,993840120935509539604862336387129233555612997765602585,2052652364263082177601238731893233334459675,307099775862982121600982301,11329900260484161721854398101632109012729142560,8478221264221176669030409918753837266692657485802459759993060042705596232819864756770216794496289,8478221264221176669030409918753837266692657485802459760069285287143528318082503433024468320099618,1069691426925276478632840240420,2177975977126149143183106119928233918471461,1481077686832242582297137764856648096292134,265866208472098048201201292958958624039,265866208145281879158458834663489674536,265866208135380777286110816674767183145,265866208075957236958477523862554156330,11330079951509727899125894320906227926481968428,180795615781165130381827477201077706029,3763492480380742175149576854830,180795615781165130086607554010105552175,180795615781165135399702148816849509680,16459332959769405722513950925798587449825402161,3169272790188116745079097400626,180795615781165130528878979239771381043,265866208145285504607391823870806203700,265866208145285501951060677256630770997,265866208145285504607427861463918189878,180795615781165125806224226411555855671,180795615781165130528878979240308383032,265866207828353509080889492815659670841,1481077684479304745669488776206011840339259,2177975977126168965943755270088110018927932,2177975977126485881012253902192330083409213,1481077684479304749296266217035495486233918,2177975977126485878593811967150514005089599,180795615781165130381305026650094968128,1481077684479304748087340397420871680826689,2177975977126485902772918997538023001300290,2177975979803763948694274758441337442803011,1481077684479304748087340397420871680400708,1481077684479304789194360003107633001405765,1481077684479304748087340397420871680269638,3307908781126934531351048035655,4575717769086439512511479323976,17841979204620172317440510586376062530946080073,1366734840804053956537292051786639048023370,3248500958310695756813893377355,1481077684479304745669488776206011840896332,44461547699371888759146344299928909,3486156429862948599618776079694,2177975975909234293243198116005423870385487,180795615781165130528878963847145594193,40242836246231177039593454716755282,1104567138421423751469685264210589217071201254132260180,45191714445102168068593947825806677,1481077684479304769848890612170148095991126,134470283622853598205973222665727500704411877121367,17841979226555030792507643574481931786946878808,134470283622853598205973222665727500704411877907801,13756440312278683612924949500141469481392127378320999849306,1677031144686099795063595677013812167089499,2069129481395296976457563914099343244434780,760349891013496713358481612170721859339046332064013662,1524633828094221988398912681936646853369183,1481077684479304769848891062580691320905057,27098388713229707098166579849043298,957909106482239596032237279428649062292743148188507493,11329464629925234794331211850185091446995000678,200237143678932442234154967372143422803200905780583,3479275619725248328994404160306048305324989800,10544766676114587078988863859841422913843910680896625712489,41657524977319447509379147341180510025884494830954,15701532284778240906555173642831264095823863149,14809480685471954810676121655711814437036105070,5715926698200338769424933321939561551020409289866808738282132206787951,870528159882983944693516517280142312961738574398757025103795559793,51022130874357525932324882877979783748985337779916458292104632157094550899,2430960860515694520167112728927873691180150673302152612428656080227661561576136052,2608810272578527027584263306826887319901186152956356862235609806636865549867523445,5308433183386240469683058154872,669741501215052879916647627000404743658874,2177975978505372818992068498628552916737403,1604522732972379404910312231926406063919266147078839677,3424326283125781490077863446323161294494344791896768019672839951064446,134470283622834322939572093274542684106821267103103,22124517204281469781004442167215627727972867456,21294430418506025786934206514259845258726553107556761010806145,1592449266742126785812457037646964734266745270385581442,34014232583082358616608751840467900200392389016911309017167114818950372739,10948041832999674270425741702916986979979989762327230306235329915756013791935642272585285040708996,2608810272578527027584263306826886589462621477091987492028889359395787767044742533,2177975977126178853743753803146270494694791,2009098880077712182611919666799948358327692,3288119874385482509203531799949,7117774803254269292195604666134201321483015971142531738968190983150994,9078979841783035474312897739569394296415102326969395230943620489046976142535359996994365461470611,1486422505706709907511571975740275187359126,6694700839504611543012777713934975237698117834342788079007,1104567138421423751469685343468975319781980315706301857,25962752094399687247799226938989988,70912369782674520672795664063962204208562488434187041088052645,2765985240126113945894222025301342762737064,28558900489820129916229593095511465,244591987850332829565536994730944404906,7563175055181336759382401160173405759979688753858144502829592617688492,13070103765463135331502226938910752933639117512372444569008,249914984625687901721933693802707066289,30507200271690417942834323058761138,249914984625687902017081598984475876787,26936109630568790988305232090537396,8386827364322297236475642996546955248066702032110683790773,206045106139284562441289262621704560054,8478221264221176906182560553351654224757612164062893413938445616094502081598647219668390087073208,24621405751617025582965098448835624726339460537,310731423766882330552966586,21905774932366479032794878293679547,201698556096961627192793495873887061242143727033788,2700649695394573055270453172491188753538493,26936159180811654735048595537796542,329669152269845346316914787842407669184,8631775235681387348429593539800213840495254940630431833537,307104349088187153008467394,9078979841783035474312897739569394296415102326969395230943620492292339950947765096887915364064709,121319355060043456867103959883122723962839407631814,3486190283032686928780482878920,168832483491728631902900840635152932297,20608839766454406722777650705669578,170161792300235685547916077430778273227,20771703161649864030567636884463052,20771703161649864030550040403451341,20609434039329218375412041507610062,146161583097677734037574588371904719749265895202255,20771703161649863904442656183229904,170161792894450532067801168813043424721,20608839766453373506935746203688402,20771703161648535594745362510716371,170161792617151961939710433719761182164,168831509936067656179944581406440496597,168832483174812353887738953864083152342,12163153803728908424166984909817487608299441438798980062679,170161792617151962825190186850931645912,20609156682731536332827301576121817,170161792300232058770511305335214382554,20771703161649863760292277292834267,170161792300233266368111272671420816860,168831509936067656179944581402413964765,170161792617151962382486343483633114590,743819086053059770245540413377967186287656887976048098437585313247,168831104228478643762339287539533618656,28558900523671823698818294482771425,3486190280671143353192761040355,1481077684479304769848595446294553651584485,17841979225223287411462933507314387286301842919,99393441059059558270387457285018872212626344091112,281815159004974888111431009471082798570,1524633828094222029504604302233673968819692,329669152269845343808517943360749444589,28558900509164714061614321861697006,12947516120027830731247183877404795400671365172332289400303,28558900523671823951052871851023856,28558900523671823842946676698160625,4536115777825301100790985235954,43567457720965612307584063237168628,168822341306391234731265132677156347383,28558900489820572638087370983251449,13069882280006725543675329592384784220734633179627862990330,1382991290348144682265743236746559136833021,2003803242314411877215169723255371056193023]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 8798803192006069334859857331449297789937818497088406544776762420488091817971619370414942748252743632054620285722530552051892370368253276786384395740933380947903645347398912785990529083963329268929508404326200501330789455293816756056459176126176632429854879262921909615807680953299405993090639261856605625022840935680700649857482827660793617775342158763089200194873531135478282685291215622944051667812660776529128767538593734933062396185635733123190244451639537615450475036727986679857416248732753895402264030621727100033980172752445582433236735779957702655564379426336210090171509822956748350117449851712202779599278216307248208398249531249063976335579334270015023814329840362458612899955008253091870964561349534420656181852054852121176084923286766543826557918358528525926127001785414406463677029042658267502442304027994028066735090997045874559411873843431618345308393409109710461937235645973508001170686087767849339442932173390910121977935768579410495337523141764669953908516893480053039556125785289986575433388433297396013720099381633670339872334844740229895685441168489999614233845148288957059928325365858072909083896800394545669113628327851616131923270403238201748928269686876319560566286507187715693975834380736446688423803811326259505517594451098575002027295439392103240761381226152327803718420781360485323949780332898246286848453169394257340389421065476603841292218354855951040457981977672353231744759678877679736298273265021763247562719269977415764402971568737201487124006813116493303039550156819066541488429181032577620011989259701739734090341359146412281829656391879705195590159635129058517429255252548729229552597930620086098713697167333803130344474813719198477670349003545580314861205928228962395764619191815770079944818814135950823432368606214169600233042075488276882108006808394924381255065752612629042748829110000822289005027610345541489695013617065083915227554312510955688673683535562346428884023969667934088757006515998488344336208968473490291091377757154185390580431942354466366621206413824649619214040793945237486971921727345868630547365806891427221512834215927431519618656513637157950561162478400416193006379015059226986193894928253960173761351281450809328222186417914992601321557740188067749900424358654019555446443980326027997557225318195100725614090296786746588687238342021175635243986887502328293291953834392734265651287140482766421090073772042143890890488385825010097636327912728571634148855530697457526631253285658193161805995403527454212104449604889588140550622177825498574346220651934429933685799293562877510862372491329581723777405813927492933580187897399007362115347196964828316593407304929857596427221069746832861495416703539100444855819518812783857999966976418756984463456345626975129096123806854581740136650789912022207290291827268815434941600386784681192586099222201490619843899507657008201540333746862401964315721462352474661785809512495219352984729167657428601028563806879761009208983183098232796803845240439613122926736773640246595776282106897692344712136828845042617518219543246904515516284933065412602695004101980759977745952697471706915927983299944746562438487085619041306871653785063669197645621799125068971239958107884033309191733730130890774009466137433997868710426927978031435954708686217789732392835201430368133292537796405831318504024949607941130110752573127432300731425329081322211166869832104794223118735170023289668389642561666995417160902036796385683922832968243961785416521708710837827461426292026529530889001070279376103325384362519597825685212824768137738421329395657446585200719932531014858199736835368869490166959688459484793597570024458382231566306506840314446424806937976486486481693840248782742055430294299654552252960214107157574606849077711201507878475281029161637091385478221472129655181147622456813362993931346379549603869857125713136778213700224662481239158628475520715733892101536154334940167083962451859373398316380181191165699190986649942034261189139581559238036937225387098819750586824417381633355195624621301207524640258785343525320054435026003878162807404442500948926677224350693128890475158685785190261916769630719369044798601007587986771361243519041008303084979785798694526033250108265846617334661465188592478662695596128527566146410034454801287350278)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [29856905399157844589162622336015872,402582038136814802204466771,168822178829197066265543118548449271567,8478221264221176587504637022508246131509501617954889508143792413301599123231026774125419929116439,1069676919372557115727129190168,11794846019970925699045945540233237974024161322063559663420,195846616803424530073866037025320843347672884649918,128627755303740466711327482360767919828049760853953,168822178829210365630204543393585012676,5308116416365143767824230666990231595281129414,69453588596499878604837986488387552309325837254286454850713952896944487196439615181403919896505589704,69453588596499878604837986488387552309325837254286454850714056342784031161732508047284579154041872358,102809262286065781622095109311550712417730472753604926443333576498534026867346234423165968059952373738,254549519184602224436110224856647136861139310745527766631016126320538894546463311055261625790724959414018373534822056544300015615]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 532355767394960618114698812600874943470977143767873591118589296525023624097369333553362738808403358203598948242422103979587905796425611322408116044970034154583001530285206039273680914837578465878695212883807577399580944265662486730646056777953700153227555144024968774094790614273944411174415714167268541499867637527748600129125656836659316790586778929393325432598368258449220924351505154580210202404332152878116057729124319999562402060960923046002878465744547838407601200726761117954183205539881190978972780936112395445188767190680654369659478488802157698589431422555661703252398335225614714943645143993995260623317927712622489125666672807117852455804396418716734905858547844930366552189521498818292867250573129856996298258121232100644836440105595235138318074403214002639922613122981786648527631219206289734150545989935207387895326346962614531931905936222491088202989978777269721255841333747325436889124729615198339184798565223104142001896438886459564397758586370797265926845779200414219010779965703679655148374431422557660809119126222696190413130275916223083307431885241710212214078799508345150567276398141641066980833592457611342713057377748228626289233849791814393201389120378441370849084906151555452564042023916677014590925161348440083395730798436820364313734222525190609289152556561369552099959383280346690147172378819175498324626429900232099573254181338567554536771693297940075129547009887502579593758532803642039369648038400411339808950568132261763421483751492669772220986094807371536654043201948228404632470902293330208375183974206807119219053529729173243660426359394058726944459461544661899207891913205596514623792236820528591577475025040938238126987101246034326980557410288589297027751183856418000267920683743172086995705161542342465308388073980488695201400014668241908428648834726558047453077716570542036872478447520186953077994704736893501706872782393137891127219734347066632864331026759121683387450636878908092151180798960183942690081772094163721183660268650657583641784633932160616835373424301219203524853114957298663305756711369522682826668935523890177004322283056126060914470552023623461277545531573500159234118302625422533752404421238824503654097493090463013634467303544376359699805924323455844372504945252623398879666953540206849388756235231147508057961708838781050723590900253015542493399429665199119766486658045582087079493274662770038175492110073603420088689400672623244757189321907292535294587289794053745896064353140471553832625058931290490107015129272744336079513276492992723461045638535596541538788083935745664935152832585980043788801651574344882761278531153116350326825130835560819681559336218461060058051939799323012648568741328339618061712945922072205552279289106206704973041734651027577891986368097121098387846085871385449734686772097373374512687227579439651642118249207076153458448246)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [8478221264221176587504637022508246131509501617954889508143792413301688258540632780349100190179517,1034939119167624095154374636536651139100280959223008973162084034826855360689429679303355900154,307095052920141854283800827,307103317637965220652392700,6228492938492718283588934609588521037172311499564650701063,168822341306391234731139029692861915401,11330145279740460148913507429269400848244351242,168824288417713192375265654303674605837,2177975977126178853743163345087556204536079,6228813244119153518723571763990166960690552828405149966608,168831427825898514647701452309843583250,40242836246231177039593453910532371,1595444614258393909826642828961561275319319438706188564,20608176126610527227208282927571222,20608195960244572039480577746805015,168825992159932977289641647120147554584,5070913132336810586925625680153,5070913132336810622118587703578,307103317926265965548282139,307103317926195596804104476,307103318178397175936852253,20608176126610970003109259564556574,20608176126610970003109259027685663,307099775971259828219552032,307099775971068512657875233,307100366302975838641856802,307099775863050291860349219,307099774854175805069992228,337644682632591943587376195696091603237,20609315139055679273643163684577574,20608195960244572075518173006799143,307104203189646202951803176,307104203622125908134863145,307104203621991767179370794,20608176126610970003109259566522667,20608176107266976171547088184942892,20608176126609789285381154980241709,20608176126610969877001872391545134,337644520274276282092053875058699804975,20608176079457992611257321358631216,337644520244546377302857073484476850482,159315008614364776814984670153079013907062977077555,8337787521634645308973926931391182672990424298229921816884,356253711046496156823147070469241381173,353595255054926325077339456348680692022,348942957069679119522176131637699486007,3424326295380596937327513257248379833487334138752401434871105872339256,2983764625484199120498679054606510600364345,356918325044291887705864444377319973178,351601413061152224214249216136198594875,348942957069582392468441602015637905724,354259869052722055960056830256759284029,343626045086442728976826373774516527422,346284501078012560722633987895077216575,20608176126610822519241858456265024,168822341306396070434471533604112441665,170161792300235683924368378778368221506,2765985240126193188564879142682614137495875,6228813206115516428318190507457458707338423374938097656132,13143442065967976020236445921466012287449149139066489807173,1053712000310917601258002351844624578029231796629283142,307104202613185450648379719,1383022527774171017657032975475254538281288,22658951087114342696417313383865929538234884425,6228439048541149770619054581268643792586766318427955110218,6228439048539856300174950613710634472775199605318345662795,29938074651652084873393535770960204,13069882289506709106649945738748402399918436254865237844301,13069882289506709106649945738748402399918436270258937504078,20608176152003281885196365321380175,20608176126610969985094860518203728,2896652329409956463497373729284106960838993,2902096847280285339062069531418030317347154,6228439048539856311063986192921388474684971556735734096211,2896652329410025795392390758504330125451604,168825992140052191743249101990615064917,168822341306396070434471527001673474390,168822341306391234731265126079012577623,417983469384161331827163818248659769125278959766118134286848729433,168822178997587132539929628467778724186,1383022527611862213554841639955647165374811,329669152269852600905210493288031592796,1383022527611862213554841766076227941048669,20608195960244571949401987861619038,253323245952945835510611625497129524307155201025892112362476733549144174600543,2896652329409956463497078617407724090106208,168829238127932307132125065173004591457,168822341306323533114263102988877603170,2902096847280285339061036495735504072974691,20608176118145094614493343409152356,99393441059059558270387459705822531031196823757157,20608176103640051210814790549348710,2880318775797345277400413556542397151813991,168822178442925920395665954895064506728,307104203477876579103514985,20608176147164036831871297804345706,337644520274256935294082929745820262763,2765983910005741670531079600301343953002860,22658951087113774709644077736346303228622545261,1053712000310917601258570378163024446335320834561810798,20608195960244572021466178969313647,2700649695394573077033331588895350665912688,168822178829197066117969165958772859249,168827615366779991139557355400769577330,20608176126610822411142259299361139,2765983909843205056442717357185860481982836,13144250264683235670025878467038818213509170359044590346613,168822179037210885203402519521574822262,134469480354989264849992493024261618585980439110007,310731422901973498258268536,56100818633011895472536617393752371949577547802637372207594875660151955833,24978217692742880709560861896903224928812015994,2896652329410025792974539155303876848066939,2765985240126113960406054371378305211179388,760307501042462914639459527770323053570053829772288381,200237054443295176090531360490808457147906190090622,417983469433201189500738309209327491455913356622196792773176303999,20609156686355804385855452085625216,20608433644740970368546838445334913,278652765851048009010009255104319790124779232482009463226500096361989608153474,1108273905010098151255458798032392641129085249384860256741675667137697309859453717604345160067,447628265661634998535138691523271717266703780029957196423369073028,2700651025677343301484253011425283675136389,417983469899142690917182318765521688584947288761849536179060449670,168822178997575046676294732492315042183,20608176147164922671962984215224712,2983764622400658860618617227624164947272073,13069882289506709106661244257862042609959339197370539811210,16949949373410885489404458115448750629228159371,106265644516965813561220277988298523151297060581060179864428940,168825992159932983782949604261438169485,318458285226870975046907141946641429377749447563490318663627217832869781152142,92810974183005333942904753695566376666061112189327,6228195308377508473410234038841919721873946309271094699487036656853392,6228439051099045391908450788205169350808774122068548624785,13045362395928983590773559481585506571979000590970249093522,13069882280005967231226294106265034761946449658709952012691,2896652329410025792974539155303868258132372,168822178829195857339759532716293628309,904025729798185958063194976335864245841651681599660438,121315965363106833500033323751429938082009644802455,168822178997572628824655490022377693592,168822178829207946155125728250884792729,318458285226870975046907141946641518499061808929830122702747269038973705626010,2613538739745424577953925169529436359762331,30923247796990458093039029671270580516864870926976399026305486116008075676,2896652339551280122075861096601759134065053,20608176147161528218829850950246814,28050395789628903723804940300043905764024136375175848612507921353814417823,1383022527611862194212028526121580369846688,20608176147159314357288842963198369,2613537408164639568461337931671045985411490,41525489769457014093022350983087114088460353726356339537564553563437867427,20608176152002101293575647372779940,168822341306396070434579619995169104293,3032765283237194755478350367768216023736742,2700649695394325450334978290590227768943015,1595444614258633489218179881882903507541517800268997032,3298179350409077466809254388137,1604424080318394563395872958258043649818416406112313770,92810974406265794755038829036970330490625853596075,13069882280005967231226294106304695992638838489734988276140,13069882280006725543675330079251754853684008036558853743021,6228579749498570727877018171033467479895518817601103962553,2700651024622568823261069489825866424164795,8141538270703694170221103742613520822629327571922811920828,2700651025677343293021772310160472564179390,121681340772424271809449557810300279913883799495108,418008579483127623300520440224994058183000633818698940027070685638,56249599809690125818089772265356101635550460607452422307193287,112498119982235002870665463743785536101004261720770262815613384,168822178997587132539803512284512264649,168831509619151379788204296896264413643,8656295139486635824315876960932886255928038138935358104012,307089591692936967499588045,74126245871192501223879588248644529417235590594183961721807311,760324675292698264178751558211164679253555605494374875,40242836246231324289216501672092124,1382991288076356344286655764629584894763485,20608879303152013457999260977209822,20608176126612298114639359044133344,168822178829197066265579147345468301794,417983469850057935182691926622460972989450019379888495639469859303,23594858167529844208449983543747379276386771433,168822178660827549368528462949940208107,92815390247849644976762353718356542985523043770861,1652314570877183826235883136912957050075722328075280878,3307908780684068545184770793967,20121933111609366092011458269389296,36601582959330547507698,12489800319747866628013601467315253875545743859,2308629782568754283409138409910422914474484,3231292260725719437407430694293074298559043658148208803004446856913235769193800181,168827452939085281206353450710063915510,20608354416571813961219041644519927,20608988302330026630411814737289720,168828832142977017508632364917365154297,20608988302327370299265200561857018,20608988302330026666449407849275899,168828832172687578894311466485787075068,168825992318389304531473313592840036861,20608354416567091306466213428994558,20608354416571813961219042181521919]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 154467990922287854673853686590235754348214949980261571127127450697108092907835649465607687794730494342727757529212219573561320558597421242949623320548727172630212363780317990249298687000654321583558676394343297349980187260783280737707139173105350115816941739096687910896985190135976323893962541223292446646161339136833162481816159510894296489303186643015033922302571206074631111282347593830170547230973248539215262257309363053398033832013026586509933479493650037033988380458802428359272713138701752964923612785501566627413658648296196008077876202305147154790327623859951284487826308769790834010958700278561785768337831889721785195634370646214328958232083564020736640070472056866050849115715414954853038363086666891503933528355295958561061536945063062575484534200659227314912217922085220421470101634766646269637308268281247044570565084248822362464099223464163113137976526636359802591301983262149089646498711752116412748240870125359611443039363417104972144090529054996625644732296705204800638491881796739014286806395117958591002615284329936033213851207266341825100806064661455072639854268863485132953840275894954357127699529716561663719505599683293920305510715855173480167591570965538143543323295725317989848845376862105431396717181378336367643961114168860248681695821235610230098477754426592877618011719451282709354388342490119915224403529676514047100043444090691939609515496389000100423714636635762053903332450971992086581355829969982990634581196148028082952504639022659370244803271109896524812177887213191322072585709879224429079622119954026247170891544306939005731613121972211693224402097818037222641922915493815389409683213620358305315867257413875802628208091143278243928283588481284892423729043318516349963861028431775017752611732399539068006826238662276552737246938089568520245240490431554493041402088649947235614275405915077522661445638179668246628494015980780107756399343964272868975424181069097951429375359038685450118579975216857278275369485513085216651941099613715310484912152486605320755415035565967622410992461137674223147226904279958474203462734143246333394030745472181623521366644972834957452827776835402482434043483260819476930561414504045421219263401788751371901881887621774707484127062256802101665188289423639240984724904971858554338391390801529734269143904639290704629430284349586550925778990272861680783425979778487233050906774977266288731743263157093041653377084852330574979027955179670667073714509624304906614353630673314334904173463911500571008361537344865697024576014214576265698890728927027667088114015028496852955775159193072207840957163931702414194921546759276114282243736570745835960536630551739538551274504888970156057351280248640911617490509156455931829331364774057082379743720306452807001804211821282860707080460320067192080924268932729620434803861729980897213994582190150254772441093814072213599197967059236856194088830774754634670202105030376944608357857054958305883546795295881998182735207931931996849571546466274444049372333037965770843612588988521471665398507483156435219928994718358295156785995110055768170197404848374931586904239293839230576568351177284291035826934479834900857783387661026328925444126802509085504144600843799024462463786415645109637848205095247066945555043574528685571241034852588588639309945907662915232314060667921446349595380673144050649585892577041896087698997274488839407658183052375075047890843370398959512963049477959494423440063407120245828170614237106669523877227936163495091287050447206224568069774573033387063215762903509463819594879006427410106547141254541023596526072747655043090904504616017607081348116802762272711336363295773)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [20608671370334500128080759590756865,168823639380552676882484662956584083971,20608988302327813021100954394010116,20609315114873620439880902889710085,16414731488647610877392913737811381475231408646,1383067730532279279068956363242582162547207,168828832162799778157782524793465610760,20608988298704577697422607420760585,11419364587442217206105100276417783672640905738,20608988302327813021100954393813515,16414731488647610877392913737811381475232195084,168828832479714846656414629013530092045,168828751033161360008713358542227153422,20608978397602705349404618698269199,168823639380556303659925492440229978640,1287149617869344158730747443417818975713180768883188241,168828832479712428214479587197451772434,20608354416571666387266451968107027,168823639380555094734105877816424571412,11329720558159832536891081115285694593410834965,168828832479736607321509974706447983126,168831509757782528677270878020889485847,168823639380555094734105877816424145432,1383022528828856267482584420665419450556953,168831509421044699971958292126598832666,168823639380596201753711564577745150491,20608918974062377716111806485242396,1383067729396424629241765482611514001334813,168823639380555094734105877816424014366,51026070266955068987073867672379911399624577623473592547418656,1383045795673804211935968257373326161748513,20608354416571666909717002950844962,168823639380552676882484662956584641059,38874059575329553734849660253397373836127152463145649909469842115137741348,760274131601709990162997885070932859712667478692836526138924999205,20608354416571371689793811978691111,38874059575329553734849660253486495148488518802949689029521048219062215208,168823639380576856284771037636064649769,168827615228127077600628442107317068330,20608354416576684784388618722648619,20608354416571813961203649018733100,168830211544919819495788401669398077997,168828832172687578156315582953941377582,1034939119167624134055488348797809353608106953620958668693659047906116380042759290326494585392,1383066398788898234358889195698081517511217,168828832172687577565857524239651217970,1252389994361172439335977674201381329805875,2786674158654024007550647797688451475581748401248919516680136150466810835284107837,707652133593220685258096935046937885192978794770998908137166348868,1383066398789046788376956839820155161158214,6277862084180408192324906044345088007162845326799383568967,168831509450770976507632442739706569290,34400878286054996354869133352149579,51026438095824105625448861354554719879647861308831007867019856,20608176126610969949066064036110930,168822178918348094415889457843326427732,993820390350950139654924726907753883366272570145907288,168830211544925864125480991760951681625,11329720558159832536891078458648250420499292763,6228684518705658158288436848347000794999010833151527002721,168828832162799773877705534324527866466,1383023860653188716259067995401524303372902,170161792775608288296404662417627161196,168831509876670716647561324345560539759,1524633828094221989607838321402892886712945,20608176147166398015112732627444339,20608661482532877578846217941033588,11329720558159832536898331718183812847806685813,168822341306396070434417483806145028726,249914984625692740376979496070327018103,1383045128463657861193446859416060966740600,168822179037210885203384505123065340537,233954513070112541326087055182798889594,20609265625074391216538032091308667,128988849100663500943619083442087193073306906501758,20608988302330026630389794976801407,12489800359626816159376453652197155524783121024,789893615760399456595291930044708573502481122232427840062269137644,4660951431434461274127849930153244965317699104447240536212033504688543556319843606382975950570655177389482868,86383317097998951235527954462161175635308213525478500482687863,128983095350493317943826121997978807315475684500349,168825018693403686609094247113334236035,168823639380576856432200868437105582982,993840120935509542262750361063309478922276371788768136,5397725662351834653604645381002,253323245952945834104295571629075240748560624468047466395191235020943591056274,51025530624960521464120721043710725979976553050573018920756127,233954107164425313196232621780955407264,3424120579788684536597282751470203340172688595051292069041986989040546,11330090843865131735537396742981179479553483687,11330090806646666723923756874959928113936999336,249914984625692740376691234898991293353,418008579483049800165120217302194339436581686705887725717739905974,417988692472300469497202265837099695366176380770035780136929960889,69453588596499881215447536053388089166917676669664296403420221472901465982500500475178793518879581115,901787523482329777652721008407685687136652964598329464108174123964,170161792775662696157023862032029885373,20771703219685092566575273360696254,20771703219685387786538046751450047,20609315193465016064791218317370304,20771703219685387786590823309583297,20609315193464424705992795663770562,20771703219685092566573074337440707,168831510064860572209565919847842718660,20771703219685386651492388765574085,170161792775655441568512045376944350150,170161792775662692467098586537817154503,170161792775662696747752061948047336392,157122756103915931353818817288760485625712011027401,20771703219680811895052478466892746,20771703219684059116484613705245643,170161792775660278305690877553444594636,1393965406418228798454825722890436532937677,20771703219684501207776850707096526,20609315186209837130986435721438159,20609315186207180475580648375329744,1269191417214444235142902352633927101127765149913195473,170161792775655438912126846771149022162,11330090843867646774142547275714766786955584467,1393965406418169377333825504390372545438676,170161792775660278157216205044736533461,170161792775659068346529342227950281686,168831510035150011266716793250263737303,168831510005409225112287912676227425240,170161792775659068346529335623364322265,168831509757804289637406011715242828762,20609315193464425066342338506138587,20609315186209836770636892882215900,168831510005430987990704316838139798493,20609315186207328373792411223991262,11419364609377643222186705661794846428978652127,170161792775646976431425581960038065120,170161792775660274763591760633602712545,170161792775660274615441342886060172258,233964736226582449571503763873177019363,418005165598106810280718848308912952691555952192815127232418161636,11330096293039682001040569639095870325032821733,1383003253805844084770537568009959049143270,36664408835248551948159162307660655202126579214719224344081459831610909674,2562385147680690885088973815967705756361354493679261974426386901171573871360535332067643782202139632632324518704004047862,229778756919612088188844905264339791091807872291685518454031928957341441099548547650954239]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3574211016428023594249069058710832074820805343185266828935884755337437446876703373124475488581541172086042663501726011950703427857347882132543955243256489854807809767676327860921764850194347703916808544616703020895068025519858460373155673502986979883169723287535630844927334514500542064152128329784667645304912052574178807843283444136913438868316230609170575966386483467775437407150725166950214310208722769727151723858465916474969096107742969756583452189211446381137863625420339756055510136792565707619062895539216172770376679757251492308349562920865517335957522679570790708371110760834069683529021196822528712430802853585319764078657193619085740686315419163287616163473900283737119247122048225033550962688485237762430993750425335928887871434787596165719612802569832238710003982702845823683566609907052757649175791188596286477626773922047324778228621564600300528118821253384323451723365016902532155432529557662000400593813210000162651724625930643675327980506560716727848616034495384581335050264275060276954629844926821332976478360660927685638077735700409424287521373325327322229715911315947238437588238112909602775792748944006383390533061513538619070934109811379132209317028721044388265779132766937372209217557797504198024268433325294919449555400559407375324240388085673098462887285850643446335852692644071623068369510620577674751294629976101566698209412532187445581015594915708942705696323244428091624885620972528596724160092260324584365698202154462802981022313274592962737173589001555421067796448651728416366156887657029205456973059896132456025401540724336770848721007678279332819654790459622247984204187085510343597214414258674656593065928219527389527316781784886244080587428420413276606660949394319829471687650587661595454789207094670258586942906469985973723900266243152701470205534702231858517013572726253388001415714277967726493804526381997686257454943581128063140432974570294575121850045034227536101311135537988587474250493143576472017217185790848738004019643486710868454259978564121588666209916586051098611043501033897149658363875343017338477469845847301826134097012642716023545868005029379793470801919949467857535381169281159226060872715189059933049080104510764851900890092748210826076457177556571125303652435656320667323761093435839547602185773617912575672726033752947477000391003366604881349529348462012199517149974526106541168672688485574808487263231021938846681027061145318350388857004697533497928295786113491103922570741334890685074276855579290936146662977200133515380810355226830657712584338434153262553817100592898468510707454757689845937218904637492427558327583464706078155277474937137405494579666246445700105551285370690547585146971140868609215594323979169806101801684616786581413875123638859235456944872958559838154324660801164107337446613091231486998203345404185283443961724411068933461630062628131645123130999179098399758665280957858539724350422224295982298144545993810383377090892298584076493017270132185051677699452489659081175454906752172718626136813397300764090636310821850368297583708597231595178288431889902354723336885885934204915266751977547089372775332650880009934066567294099164964222346531386557729847704541785947126632125014454887908919250211769789793796774591752641301901283575483450573205563720599174650767627275376022879721883707792666587351773472769504635243296043861721714836130494241905764671435370151111958670588963683435970)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [229788842578278945318813085885504373550213056020660497614362724418979536938138,69453588596499879272697125291878912711767850843762577558870502336179536918592343057276438677429527758,229801653796846370264743276915679119419765818884591914530072310877757943194836,69453588596499878604837986488387552309325837254286449734298512699093077037026630523542906202308584919,11329900246525482735769224071107666860234417630,60517936294955043885165266913702207546924810802128701717099883500144567775,1383022529072245182726847133567362114233825,999806702618771041363596527219303735727033092820968930,20609315186202458072965614733239779,168828751211424727879597649913987999207,20771703219685092566504891193173480,25742245348092115231243722569103836692248907448819124976700938866753819099748880623084,20608978397602704917059054470702574,394444855951225673554066824749847263665319656739009651614356631050318444635631,11330003715628382896223674959343206644201301489,194391047229660621177180885925862015728344993179122,249914984556357215335738295025910195699,69453588596506843862411230980789699346609512098947820553738131764562247347258754154799348124162827764,3424120585413776923993557555572159635526955453063480105154765534635510,1595444615418299473430942950063171616443933553823163898,20771703219676089492437444824802811,168831510005392297199262103921676985852,6228762359381575777986500240094185768105957682745805055485,3424120585413776923993557555441491206629315091556910490962104351303167]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 700361297035138426751083713414999311504195796579449976344897757894775167629686063759530568623662535834765623065619998917240292403080265977054604390026466306379870124313159100475355445129791524222491577156004564209682504900861920225972319055856817853490400795541248288371516629155005092943638858857591224670511222331009029394012524048045862107268720700667847697426480275057115307517700109369455671617882452586109212166638599722964587669893630812415727800288928390050074208423825164516185922342557713981273122856769635998966193465058751769580589775457801954955152101665510415882670012853239391595128397167747646991534909199318599605038507463041797792345820200556931273766009726944131783227694725407187222347459253070145221911714653673925973065824728883284176716332677427206551215752369553733251382519353113664728586558077923359304306818212681274648511112358550626658711744592210711897502357721289744856729371474398580428651024328839224149711854372276564236298054237669806112348752563353213613775279802495680168114870820696672670451201756621933809040442554965643304448574622569299417987192607634097293272543605212556208567075457914834669114010606724738773205871439631073459825176492358560360217600277340357449109509026840240377298660655528988583241331876977586740152518897856099594065973739968182862238325228855912838409679837209185912708527531418144115223858430646427184201205455936263308698641277307530815937855346534667690693067085875156332932262228769845209475093201486658912639575286552690435457504877604416160817374048839020386112682628925471277022189053900189846680437084654550745702734704876993013852421445556439848348261890134464421545971655721423141422998454131340544820238172023692816831009491430766175132216974372905667714524604693438240949880806673275392532115097318734471258966548683650102768943198275195432193407576102214724976387597412481711094532948889326334196722437077118425478510585933205936853127078092703106412439810839823478978610598263876553597906756857934866259712167987254675706081738439079880821030097637783826100465239144852368140482953947383251057124555861142715120734695270588807063451527769766314516731387111989945706171331863052835714478215520525535794647286153878306880969613357737535903472200518387506480670787865050497267069904674727480263786449304335037152756910664661920550484402954900063568502823626862566786097077751043976560680940072910450568312074818530738530279530240622493437256044771091256838595904268925318899275658892062001240776308651242840352886040885970292728603930087919510417007826195075016344239856367003629344186920537100309692245086418240658707459642829232506992197322033049074771095405585730542478761724001742474151002206635461378212605886184779808109605986459458243377016091581443340333115503142803124032901780883396372235653701424126482215138313636592183491953949)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [220007841478542279850506846790506063360,253323245952945832698175686168987412051333900269792769130993701667421598885377,307100366086734873920677378,168831510005430982825489772055267517956,34401264537855543892709534736852487,1677031148742571843706129690780564124739080,249914984556357216664030039491308463625,417999943000423107600860800136058647612012505275562421281500964364,93547434836449559574314044528880170270003495970318,11328967387605753185222296583153971308533557852374334711317,168823639380596201754216011719965550102,168831510045053534237637226843395270167,23773977372916933392180702812241132749406184999,51026070266942644126766716308067411241365398476937360478316072,2069845410629172720008342686983055677738512609469524990150798600691321477628564347079265363573,1269190685883757165286270714953091671719537206650742409,1383067725339586233778243746635735798130503,8478221264222026838672340128808817018432802476790099576201340771478340461867294347075677411452836,38182514126314935581337949706043288220927330116483783681647921280842886459063746235980698498275841321470018037688,312791155594304664337042086813534277222833024087051705051257493000670088938985911842893843548994129372658017460070399]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2694088451279778395400996771935340039703343304170795240286227917412262241644049723971029039045770352193205089798110368902456623052700454973551294425681828009900960435383071673362373971004064957337065815395384054504202168638132674470078608004330953122748603513916402324983364422014537356181245770800699812284917055823419551717079128478197832996683506334199952945302325549933920463752464734209757649519147562463955912012649203141680999700304122605681649352526806122672964109686780661272267718273692245266202757473843216427280309228165163218620311014527857109758208154756652180088717933087734780549133808881832943473927239976307700523292206548571371334717107968194677667390124715495534260610544816679485779245817797389412516484827409402883185164754405305527335259998157447120898642113449940755633410654923541900897003934431931717007195528140556401183205480445874640114026905199169628917342313456019706427483644066922371033624073043410510416725815146410144668470405600021316454894406272775899059064567858407931068273102319771638838014448013813169071490798977095346793969937702912637166981507500083302256463402975462922282085473312783461992147523055313150089984881727829922983166328716105350964854343450425328519749535678121513415448432906298761595568564724225221462766714215677053634655006670693829376514914806562708693005685933005417347779138701184725657628383668509418238290467004010670234568115688445798004704616527849519398345159628950562583348562124949851641125728123441886305025811328859987829174638037898952496318417239100073136456502801970169058124753166515401477960658879864545373463594779484037176093940875216574085747120234310641667594161761236875844694281676368339317039680586714966114338934702372673676573017686300028033733108631634414780767649065297289583409833701963563370023801148659087882302669114337346628816086453956916327932405035517420078978593026088891552349553060278719247595419082494363641140099565811372144699821234817209367426485494373821581486819539407051017084649795491294815275331831885330512828143288894128162676124247978825129049892488225163296472708109403781084112053322317679482038023742105308109729168947775500675380255955235624870902791396754434413806925554892570663911541545163992019758137491208031551221718227819303215803266284303209413343473680057087126243459801800786735560017462875570465443698895535511365553138050841721910021513564073354982160140322764921566658565572032784353640445132703205503915426392809824298453208849918927674301130581241336570994755339590735138747427777411186410721044592379579892946786788871154537548935642805608550944812851181694810789131849050177786025901006455298254954012748210913592063727359748900398010735523791083799617360426058145268466196515558345226680484126605878810336738096311098824191092114132925519057747341250084823275192254976049511234656325888934882074388490794075354)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11083774092128645333817917731666390465637526315146274154569,6228813244119153518723571763792069954642533452227322685680,1034939119167727885580119644629982546195410458592541452173014743937254626053783407559981508866,13143442065967976009347410179995981456621161701249907042564,43486684641930696417385205661673733,20608661482529335803984065707124998,1383022527774170949956301633336081159858440,760324676095552307933519574645519109426125132206975243,168823639380556299970306422137990261005,93547434880005702377786338216936075207427513395473,229800991229193787160269971343458751581127992030710667122560402499373472557336,394444856045620049114300064134089795715538305368590243895756872526263756663069,8478221264222026838634344855622405772967380674157657155922350432636760201055513100705784823654688,1034939119167727885576696378441974426556842819684852047548598993887058114322422795544977058206,27436647353390628759247839780679402493026221150931508620586971122431582073392342456498292507727393921828093308800102534588843,307102727270018103070108076,51025628830409587543086793177544389121603617089473680993364397,137757858783076832305846511222981278136345355725231,1531977389545228713922920550603587185045370387979554216063703446142148567892418032233647024601,8478221264222026920190874804580994288257604957470270029718305131450857581710821165354369624943093,20608651522187884595475223376472566,1882543291080262662126605791329658065652636606295891678211677010411917576734583295]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 25732071931483638357775444417376653167018128770321707946955254327917175472283797791344450726580860428454949169005594862933696078239805346059921197699585251602102682615525556945119236700714433143577900401953821947006715449054770035529049423635667631139302099934873063028905131984634472488728383331324990061372353662352432485440491867402569998361648023232004188338056206580110642068883036048352936694912898708687498829768523643137520803751864103804698751648049830780701114835434909440682242514560307117248288024332193845245398526267012524636182309190623972864884217728581212227264451312882682668271701610291598553877523763600381607785675491177977773540446853422996152679025168096152576333048831232615622388659886191075029698713416310022128994449019527747325696705128065051778945513554202583133923318581552335105601262871489871523021584442701718589446799276584361609194530229422587936641100921430753302958914230062325856954433237989746164200117461718789465938430477456866861782793670064135372288058768207751955011014674234204281455356535613299646331240457747840925313101669839473733276601043025289981394999554231121627827261401789683545740855679084357535822312335872990979000006668338635986315443406619127476591346704634249690034498275757801999079553664516563928690393775715666142949928106521456226394568525672402382660772085933500522297920062351073574522261877601849717495571729466459805411984708452374108629170737989544316911616607768735242878330505518281804541164677800548187329666622083387464303163974596341691895042474038350410076407425646846819033257692519159166072971709991916198498558109381351294904094029665020145591077991684320059992254082309432892580278971957694786437631663811299009229228605067937879407287877007885054446044283161206980208171482070142443275015404174604918526935634005338435323204491158419656720518852738325672582487842670050550188599845188099790071953335328426762279468053381851548748021470667041421387249364696681115924205460838077959539315180985824209118104997278831527494430484440336341028793693306891091704105234618774177979450081785265049244787387185310043233138740537091286302539724355793606471993890323950404495478781299367641929225260560650448330475583086616243252787390812890804584317894028940809638778207579951759545671238320750324460665489516971819421502608073087376464405333737784648235052080955031560834859801431239287208440056769479949340003986661923566282637368657564275129992898013073155556695836488862423629538643155328562541029612051957334284752140756388061541219042430173939978694197776759885543791995961401497798804528551210112096160111841802178777302354796262632744366992397246162067241056881973036073504645869396483594875420826008339400202914131021988928357740527100476741002650480599244562643970403018192939276782212594508567289249261408985160208717532753623458688160755480676360549255617900)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [2613538739745424582796713114679732441852670,1383022528828856266273659051483328297085862,2069754887297533142931647982699045227552938847230362584326716926726358966593028365749581884415]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 19323280842475214804717267182859192547572535876902506022235168862164148827296542135886623298758144838015968815691092526216050757217870671137250746368085138237441823081174236774373993538309825476984581400897076837864879321836612538448705532875368214663204409523287072668315912481319497762572627270632920904832668757418588151822636355337757519893745677787374506190692062926197137353732591194264095558612587423224648454155545210453095007415585505309191990930360513654327582416822167995985803930016209324939913929713171094436947870543565461093407163043343650670672800113909897660207347252441232326976185580320028589694088596417446994523143618475265289566925411498309167458088004596080348912637571525366400045244341937032765843214200264548139755237734838848290300073209875196176950092231265323887589121962512603102973041261011356248609850755604941972692870020280187860040742607635683334830633873692430130537734658630490057955596285382684416920566213201665878557454557112630150846318603730930033539318133616782135621811427065264311856409201705636814979685904028652963549488768536925911009134333571486635876150599620412439534225626161639143366803392734396348985016153898055381662730789593078862277540429461401428905330887563029063728980916634156030756254142805595116825820472143317804932160780250345643921523203611403684479668421297525852416373254640879178742497937554859728683823760507985191842935539228091676797477666963852604896847605906051655953500478349853960358432765788525786490152996595118309568546416123040374390122855957732030450895239628606227733334694265548130528298155464148833796649655844648208860963366553397384823890586519487750749904430198966505929867610349284137621594587127514438487114777951469167986381694094552770548645575066028710544361007119863854223105519823963602793216914854975229501071354539567483462754034361591689275247354592785865857966902393248610121772690969355991310787081137264876039649097191969346817521167998289208841053501914410251919100246732225773671848334680939989435374620346107596932809749942161504039023981788611634633447034267633238733103493218472166351529977364493948252711746047564455211979452955420733879049000812095416708512052697696720743261496994329418469363014965508806757195830637401045810396430142076417454887639464254158414970383186536103731207387916791407948179886219265880785690342683811046856323261177672573721105017414200249282979839368701901167021077226653180783422580230651770872149638699365965518835422643143440685916015182622856185588494829058460304173592114832564100227535371054747496826188093427389611879577825624381677399710084749562027905806522354686226963291573516397529925430221139887468200877601054163535650433130154560395657906837340303298775818532062517349970985702934146544259746388403289818759494107960)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [126335341695279282907163275117015924646959265771353680398230182307566033478272267250150400,126335341695266613178024247624102922253452265530103452576657537147809675008986711735774209,103905490894842226798173534278973340796489362759100149510975800389383554335566739987498203968021048330,310731421695004396854717451,20609315177744699738278244153961484,20609315139056564717358701743057933,1677080330746897808248715361297448577707023,168824288417713192375265654302869302289,1383022529072245182725961725909210256092178,168826154864891200715218261157412645907,26936753379943024444913925890681876,1383057094192917834011678910033851467705365,1677080330746432341580443464183580168334358,8807603649199657188650473110934682481955055210637510601280508337703025900903783904127825065418302890805668888,1677080330746432330696274164906578658077721,13738642069474773722457429373155715614499449882,9321347339181433207251296991460095258702663211990489428715536164138288278640079503941412687595190530164763675,1383066398788888328420723273426623975107613,1439800539547232140996819523954252682123783659141475358,13738642069478586845172271741345897167610063903,319035490691580149267158776120072350752,9048613997948303372055613799883365407377391429954096442401,92816104192954458264583094241879035268871092448290,1352999767105547526100820035603807429635180761344125987,11419364609375696091038371364372037698228595748,993840124236057975175176361103516992417005403533782053,766340586447803734414661372460403666130396865836362790,6228813244119153518731550458319667954058576804531155119143,1595444614258633489218098791864614787090063953909361704,13731920395684002258271424630742981690822946924421101530155,61873981044321439807453416566313419550358188043117490767932460,5069029512873170665652142453990126231501508023236857853700005956234287,254545552848789482944516513359603852604100250737991264752561349559863643763005154319451506096087475021476177783822066170399403057,5318293178828810115930768190514,168829156453515639215261171151498652723,30923247796990458264684518021127348724189448204554572222449946266114829364,3424120583806618233305410830444217754574651768766988461130306184916021,168832076863005829582693676738875403322,23729375882526363329152564629352858534399781951,1592451458905379806689948372108431859321395006720257375,278652765851048005595045141899593202731297430852208419774327602332683766705505,1382991290348263552317907537393816025083258,30923247801932195196462701393591329165013477511147946101801545201239567748,6228439059868411995162568393231108026822761120891293248938,8478221264221176587504637022575650938909385155863730262659304079321242571732217213240410367962577,299846810304397763133058514,568963797782527026916278356215074863580819829147960112849122955961298864438477934288073130591249319964140,168832076863005823236220978486762319341,408837904868330158264054200125467297422153975850691273779992932320795872637259202836384009023372851309296600165232127]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 6601167599980046551157790931369262000702279182302997180137613350240039629770298013666501926014110404504713010689856776924708106645371655867316544933948952727128487785148496256910759413298737813313818969670259204300957861765257670484265456892932145004362962147806142839383615763168939438081737200623235123616211472618227185910747483220077797694162299652124453536533092351321505054903397714407548228063672332768022048935937825844946753784413153651601506605206061848527765772562863469514700955897187717488972170109967572399771332817321826165370282399607049458476128006435882139382777772243162317897130633306948684164433261058282225158185615303152736198129168435867303491313726230224547678424604737952947853789024119523754557993942180051357708504816987604702379015766104015075284112290008210820497644729683438092095017037884536366274701933714287256836741096905580996021345054559038767625495981818911440904153589844611923186204472644415695432369818007191179225678343594124251582464276304550122847721553644618023189067907771915589002714921541537300175869169602387890901750183606033828695095105370893375385015509035384912917343503311549528502468884135959031612220539641501993244977122326894534708278658022392045516831062540333377379132474593847095773855762831642309543545446377901970135830233638959630715665591135315273220861638576375704233347660238260873846213542151162185610011427722255672946994909852590065906657965119344600934854279470789636887427679190662972460037214321002693340287827051728993556436988167942261243228923355578337920550676407318098394925532140775010027983828953143294127987641143662825948931334949799642808841433742127526746561623979003822313709450236024103115848726945058271239322378214131135239503773857376014462354194732713106701423398853361992038965295437154369908321103330398906806754135511367571497282974201131046217150937005854549431271789368002724902922356796952249072992526050082226514003375973781900563216196473620780141887959134003136536834692690017384919572237925039048079668284943196839606329937774336563591735400334994955512465562792312543517530128541763091664655710280971614416916009103247229172878599718416899153532283905087496180520580807314446492157524985422219131737509635061044710842717176029086376894455423855805131245229942759164033628221347271413621264465453926816482828130696827682123065922079128630359996077966078301992262305544030989031242269034982854708441108660191933917705504040830684936608440043973148492534692962552034591465905037030314687881905617273965713991881296176410375938686098787443266111704562491352388065334830689991263880770901310797003947060461779758776339810295686977334538821440708737065603167222632249743116035396175016002163712805949873959118769282316723791093486097798213889156111830905319849054048650587080605531591738658508719368311992697664155028351925511710563906752402687503362515893651083445494328969883524683324954303664810415280827667108345777025589532347294370408255106952259208678442062398460313384139759612)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1034939119167624095154374636536651139100280959953848989363811745686248504506668063669054713392,307103758846492568337296945,307090920200847634854850099,299837365283146665667079732,28051636129847491383487198832542785768398303181158593737488371651977948730,307100366086776668247502395,307090625052979846950891068,307098003750609330771537469,32291319492581300602383184215649854,307100070830780699791273536,307102432014022134613880385,307102727810647970447568451,307072276311779122291449586858930351684,1370957967805201417163056801065114061329167415106743877,168829238018965774248747514017849159238,1921983935365441814893565672358310819507783,51428246199595868282934248154673320226533871419622623237516872,1383045792915356880874062059966159030595146,760274131601709977738940426520798799501780562817977736607847165515,168831509619133244276695771281703185997,1439800539547063358948660137107611612725511119159438926,20609315177739977335663222858395215,170161792775660269893038769641642995280,6228813244119153518729553289971199082118493859386843704913,1352999767105547526098061588272744933214020829545246290,417999942706130086227456130987506894208958035124543157326475439699,229800991229193787160269971339073310016054220640995846689014942363970622074452,319035490691580149266312024610451107413,788459602835183581994824520746580773451128540863899968578149947596470834805240616905440300573791120109142,249914984625687903493055345044796124760,69453588596499878604897275658125878523671499713138025844778180773721861302728973568082796969373838937,20608641630756975307936956538170975,8478221264221176587504637022508246134321765804031588527429149954492757651284989847907938259283738,20608651564500434847111526867185436,417992911322199772547173739659971705962419941755325584430677995313,310731423766664626711834418,30841751198326727069143485454204229196408161093641089994491066771519227419923023015738,421300192867131257879047678181411219306806580600155226770262994749,2896652339551280119654910368337110800346943,115932766634759377805948646788592840071467387880398068525949245448949664021936263912971295102782943068,2562385147680947833093761567963831068470488559727706324631446025999831410246802739216347689831862481795080322019699568501,47691973960089945383358195775466477061663483930141304745648639709250585863099253581116095641114020309865443331312551482555445098513835854225067790956665345316859903]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 59835814552906022180784920349333081472853864383548084925003315385853229289151134877835805796874206408958030660818194952604111891499160874865597038578987350955364145069404867733369401829337829217452371128166538687506033175094763163375189779492144750668176321227456383778780114072991754117016162180619335592208742064484051563654859228410733984058536589617607112479441873354916243033426916207764688578457603884231909689440426084192814494345764837950925568017123600023866857104003919355024610070271099243738616440436574207768925038405808249296426802019158562682284685411508565691978094830719363188050024216381223792530506960214619182543070021516264816332780146622212488934339970476641741411361316459065713714864575388511995866609070823790865995085558758445581753745607697417416223423118268487291529785975749601121084647858202198018269327199136798615504890759717759824019393016909342002368168452658739615735246019934969630406623821388804922718119758306584633678760222950591695666258943346024472053365159139291135661072278230592847079160449173632299206741442190254323426538440464663741490684290353983253235313353528002286605604656591906218540915720792540126800852139365492378030551529993790244764615758412193246582417642706511651810587768793100871529777470630397593219362243317506901654855468114150047452972230865476269871492691296693719159298319614462366257817889895731993005277819357122785154186828152716987297496104466000454639390392777412582549964618793334400956921585082711382812244716519566460025035250417927178377180273064443568836829892376631025077642465925209813085881668573658679673133504300129656241358661540022642121578679965030461695994601456071981271173430763424200434517830596606144353999186659713608723503191895581971451691124188882020950754135694776284407000273273047942604659875188244290003291509779726418408208728027532881173742639573102344886601182440004694169975336559014163896988912189193020478886538791985221467545343526128033352333491970807280351151251230931324769724755148657824092632684146368902982854562789395786335660722006250566858921779710935650869112211045905321956582068266395091567226881352084981550764170394964151718212635363770984077842128131150789171184730683785076252058627512857911007703432402736382332033991658655579996207639081181397413780064232873413133412005164356010603969440551158410065737682120642617344120504098246770081857317289341544502602568229054264023760948013679870819978889783389575231826986595194574604933710382078281576410068087646301849824035527644090776859800946444194381460039250806934891525285989822709853604377799781128009363528691932064547358580099905644957261369239425447480368477285448266388939483177170436828160386066557009632950232795051412399670807592575732794887958330902676686796684242252171882867610178634525746252871391187335523726517504677583808313650218519902153551638283979396242910858462438994332826344266701654366635360804384618223324072187404207262332)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2896652329409956461077898758517983196295377,1034939119167624095154374636536651139443574927249949771414689615051525984554457658701404811521,1383024524212501314162820521339173978026244,568963797782584064918869345373747654219972972646995478945386499185872328206375914680220573936367073079600,1644360053834214040770281921495083830948146,69453588596506843862166668136443805446774044855860670920880102843587156290251307521949714983151579482,568963797782584064918930053776629708253439208643798851150413619143446183066155977259249985637839873880543,11330090844531124937285324386436108394533761505,69453588596506843862092553057258748092148782482699527422297339892357462100272579316743507908078187004,2069867282531109201774439142735994644473787897239789655801483636133571421660603073767449965055]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 13776227042115178346964511916828560441137468297341898674224974911549163055910761351899353987304880754557801859697406734991043148771040204195731273775749994014807001404382478422752376530569352289383069828897716632441821727674741374829144107624353341455815905010620090762473837030626550401751206485612807397837027318639660011590789539051280612881989227025885657755753016997834271369877016559712067015154971420750379681530069366933372735214561465308760688291491104659066694599279119555572170493219739096035182058911999150318448574581879625957118092386264429249028098951318816812390631769324246802783490385989712925671430134698968084496984708132982131468705261334071298245357811545800266643049702298490072252582123542641616984223510784602439534728262137667184722695753029514763086358113289295530111088401234556245520431579431072856382459333834690760463995049867188314306508857959939125416805657800138764959740475954551888471072551768591017801378593147513696127345638319569501749734735310246340892823453966437215206977067760215789742348349410923862913394265558862741118248918946566932982029983047349274773484810390404123988254335395984397327008422332772295429827172044443187870248330328056417956876401759730096283436839048787576977944800774881448623223425749188902940393446930959294088585647951368165800708906129124292117195505007240532034487844625877819629198592635839299604414816163293308808466325342608254517501476326761122823477607984234002229693777812567775429839611803494348415996745067202415430730768708359461171157694167528588800956725567688069758657515286306522123674361689336646369141957879875149007000761717749739575838184511723626982554483059292904261868839836686834011912438604970459843577288361830948316766501469734421519982131050601070957953439780904128136198154910173096399572308626179301615002123825672593421911684322650713688808370466880400399999763171259140520736846717449166578127092215020043519887925534437439477135936048832221312595216513779622732856320032091918796852425894839777190604849416537192094573965975967751644281429691500979977893368279624860085522446977277200615121721504471700610437598025236446995786335715953538306325342933934305840694562766339752754975508016002968311895361655944571005003091102562497746229936786994698126291458582772274059862943452383242387791609762852541100770047788926061729045227433197493986345738151193795139242810325113511125159862330175316385229195008990447774036130313643741338900600359375928459503791089086807099996986352679467696476345460104354027701700894066862857560525457538203421722927349838444820263749224308770248154019479802555785841636897973000028996785105887997237595069192560027647324943993399683507222914314012676625541592781448956259965888862714430451125256650365390084264510284723295949297678873513738600514096901)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [249914984625692740376925424283469722135,30923247959906257619986511473778381928434403667499130758169041648274748192,126335341695266613178024247624102922295358267486566134205894688764001082821574218718753569,38182514126311106724280548196661789591115475765977841285453812076199312454515571233207611061704189507106240574250,1034939119167624095154374636536651139443574927249949700633963128805819096283170049532006347624,126335341695266613178024247624102922295358267486566129553596703516795527658249507737547626,168826235717225000416272344442982413163,1034939119167624104201625513618847748972673213522349549756530697000864659338107938190661890950,8478221264221176587504637022508246134321765804032319768864194485718487719128806255554102898570221,126335341695266613178024247624102922295358267486566125564127864116926561949520968783344623,17082118707079119649188637924640844137372542487807836022149006582088165864608303931461678351828271376190613466043529110229518439761949695]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 10215109791182554266103217245511837245457236103071507101295697671803573810910415754058507154351141095855341554505752419727103627190271694707909830387003386156201139136398833823468844617353683499752738418270533282514961613237904237376301184851407713362972264401338889258231295960658773661100048838710597010699490495608649305141645701400502839103009145093611018202151267047485323687797837205435668060079664438719914054990193063702349253815870311696510880935393904317620835431982849419876427549854194117115001144066398242506228481520771663424151901138043258710340416648600395698798103916633476240267257433628617554845018210143589801758708399617996649477515407620409645341567984802893067642935198437629782627015970414010554544104804530819895240701091012881486616578910738033401511323872864731548377842799453071640754192751370231969429060923886780161689774956182532219293372971224755182400247010066633138947903330246586722417651910770282973641812531459854781214401662031598765342877796100234704204337674011612467240440255659892629595101807923801023397759918337474164061082283930271286651808714532156942488821868033360528266838016565762423267116334373053662540451212603050158021945655402785443000337497416970385286096154642383508364018397757851735575293400497577526516883367768217107309618577037315244515227936091490837902198738313210389372881671055803341221467271934412060559150111694150100752205339464249074555298674469928784522964623856080166328461270751829852339510836922502056715184033383462980935942519063992517163116963473349387723429969949001985045361795598133528112720226771022691331610197884585559306885626211582268148793711090406763653923788244289682228308421172296138318519440427976784705610686271866658140466400370638916924241183253121591448558396107604168808418553874706601447980523392187691714332731858689365706599287571389435102248198427255794433312302364994329381178316073428160554748671422077044697342209120986167909914762136923518416840408058108612322808491353978493878024720273720822618134458095680612679491297817839106247319467151907699900327685666374286273191146424403356334754101287850625377293078543146894394310136726792059474387899362232454749081107025566615294659636113771164841434885309158455633999963927736893318264474631722239721592127478870126113303264466014646696468612669310987900412523702182507789684147124993084616920678759239534016970036166818433454003688074200684669958400545545913022921666862643589030550859318832384531836926032521893486763345290932862927116122434008047558010397579092732881659636271710842211185515216342786431458622557150369334336866273210734476973920662826380900641032328805593276419753733770670534510892475412547831794477521435015679487518804321179882653623486512154174517312791142484231997199057101890410208393151836176921241570823796922698389059534823483190420158051420)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [15421794640535475241458038040051626256757601011543716499487691319313047098127686939986,126335341695266613178024247624102922253452265530108897094852968983875950283092249045742932,253323245952945832698175686168622036642001174540251753860390239359207943026007,7171852679890421986405565834738662934806919888626323111130038046340442,1034939119167727885575481549758594454707890305199018683497448189426399177874809115348891186635,411308346168610834574691397788954139614605672216771714665516227655188620619404539650929750368844453910523796946793938,126335341695266614282424989455425750607010657656297975621361050276108608194394465442575829,23139521292806381654177485101741361961559404014557785950764419813279771343151840601579893994080939639693187941451598332540383,774433391207135624344433397345677259504191675150574436012953474565265172495295527520546522256674088503830671559162440628287079649130893214332410,761597430839335779422033159720126337869072181718835418839397813187497239402645563173610966223777217754623]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 23781817077095571755282125903542052401308026953380514437177368550456488077143973333011052848291985333688148009331737484458072846006534737548108181881568573615313889293275049089969959109576329410363798403146993874643514132755077124422596303794785579392459262439085904878013854025781394715549444675441629143547923629377375881382972259947018431582975475911320807303288783221483212010939025969497585743498413168260556004018137528995117460397224997724919878130738921726285864374713276207634766552808844296991650514544756273182163036997621624781125431993332160770691593422959227710220872159160495236317730660294664468807457174249810479160183719904252342309127170566978207415342228994921938674318506540021369556841019359515373458168610424081989156254958359313099957052124074839551616879747310655191319249495780579497053739448879253560108221982727225580228830315378497383040461618651102069966360402906833669860063614722631309236062369553479494576227719163368773769072643903192694643648504567326181579166165112398774341280299176003376682050150754277271436378541658727791056666718441740918405138575630465480725331313777231663002454927332401134026580462327597148815256627288446765479002484120627849815501314114407821738356298479038465532990776927694878039473816157853234022990211471575355911903425554919796041997966684133153748151903981875507610862687223985827629369426504304979907383000081983534163364741436453729576288807618685987247413805099650548491122032735745255138580510051976697916526782311429874479049101844561433316318968355525761432601951772965359201262157590121525684917372148445239973422208371862874518649642730587066044666263388646390538301745898601964862799592631935411210274437449491388085841723866382804040548347984493455737552455785623980242301635671613012948838238190194452988707566906169971573025626013420882553733426311657566126791756756709096327152796265535609674248441763962936722769359258048105599715466961751676089239427112692597371421700289854167493666789342815847396342879351338044739549655791290193545676079745320016139286324233536800708316675702480301569295607630856588628739420251596863673187851301659203661219118328568035815350250772239712494217862190915141135819316584967163034039862723797559181369503669271484321409826707649743605277873324304705769396736025504922556627705604968051079190481295442761546365431596667747377705433773649681027949492715167271494687596775776426566615556433264867471752380459441645193641769043192300764069035469997284498560165712320933153721261451681203240586011649454603101573713134112369514661883856792401947238689214555879758565671794569177784301862094029861414452313376618800717247958130360088303988484956955428985467006668771370941125782647346252838514290750063947476005558936243879976655835763937492533748309268758621303489697071405425366771159780345559659668142509403531270195476110670432216906941163203548007324092682351959989818492184)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1882543291080990630060795659185989532671157502085457094951176705991135771234514843]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 412 s19 13824 (Replay.Compact.unpack 412 13824 9225444232455671064586367673967916643030727702422794916032473819701382026931434914807780945658041456520462546812008393394320415739551147425841826736477320865897537506466892042833268888775791785152139646764701637574059303305494714680578893670187304770432428630039666031926445146561863598804912408444318023976407688421503274459193075850820307556094773112582450303331802409629026992090598523666273984589784360692165548388469277278341151178088782311691084106811356625129808181080246418870746244774386563903934166568171711144812942588906557227226310171963285015167565348290344955231486452921546979043430848468360059807375244293576436688860976062828294792903343840892126352744755290235402376182578017649304582888102849989520409464302193671897647236865885782788403451742948321370985169227967593714443447393602359116898303067716379064137667374735838187848083898401698456724029232267876990805049732440808771930459089373098560990494492440558457916953898834386377210726759754207938987502058394916519738017916106048277458152816262605520938360687075824911307430743107820702623465909045901593097150941606109283551177978090780906318307414088406626017992190191807496494948578881698496111882164284766447006686324936127868297071852414832928796104298635654428750499472554009088927890565145267896599771255219153063372109763623855275233645322778309031357551660000659839722228642180343288699772662573600866756399736274418186246526392720817813523379946848215122110067773482456798817388000856334689668236242615511024192921154945448557623401299636245047325235248971071221125970409957362102471622627101920162221859892040522349292353095461949681001884202768479539494696947505909390866317119987575760630401558660714096051985845263793728546395395401022094769667181617481730795000565631297474984068949400980856031671197635045224406734359055183338719331354735816136562640244926901328009866663369436805467062207445779014345284887080944228957613839276350070104235225686146050134996777936897168410735621932990059154887711274501579605697213602994041182372866590782084777646560320987945236451330864122481277548713923512255525059950371622352789640159734553068419625081350768877565242193731683266785816601858713310192546990646302298705000776471729303662961163850746200)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 33018838162258019688463924754344877723308875794306052923978171104583737409544 := by
  have h := step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))) 14235
  rw [show get s20 14235 = 33018838162258019688463924754344877723308875794306052923978171104583737409544 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 33018838162258019688463924754344877723308875794306052923978171104583737409544)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b27 : f 27 = true)
    (b36 : f 36 = true)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = false)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = false)
    (b113 : f 113 = true)
    (b124 : f 124 = false)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 33018838162258019688463924754344877723308875794306052923978171104583737409544 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (33018838162258019688463924754344877723308875794306052923978171104583737409544 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=55 ∨ z.val=73 ∨ z.val=99 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=182 ∨ z.val=227 ∨ z.val=248 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b27,b36,b49,b61,b63,b65,b76,b77,b84,b86,b91,b113,b124,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have b36 : total t p u 36 = true := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact eq.mpr (j9.mpr trivial)
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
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
  have b124 : total t p u 124 = false := by
    have eq : total t p u 124 = true ↔ (∃ i, q i = (fun h : Fin 6 => (59 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 59 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 59 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b125 : total t p u 125 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 1) (portPin (p:=p) (d:=u) (t:=t) hp 60 1 (incl (by decide)) (by decide))
  have b127 : total t p u 127 = false := by
    have eq : total t p u 127 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j0.mp (eq.mp z))
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b27 b36 b49 b61 b63 b65 b76 b77 b84 b86 b91 b113 b124 b125 b127
