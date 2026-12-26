import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4399639))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)))) (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 6] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 10] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 14844413698051)))) (.fork (.fork (leaf 41233498071043) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25840603750407) (leaf 43432789794823))))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 668530540958528860065840054278)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 2] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 48933971894293)) (.fork (leaf 64327134912533) (leaf 17044108140551))) (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 4210967) (.fork (leaf 48929945346069) (leaf 48929945346057)))) (.fork (.fork (leaf 48929945329673) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 3] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4260121)) (.fork (leaf 4342041) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243741)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 52228882915343)))) (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4210975)) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 29140078338053)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 30239724199943)) (.fork (leaf 56628540137479) (leaf 727958917284696616160911966214))) (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4210983)) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95111849812011))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95115071037477) (.fork (leaf 95115071168557) (leaf 95115071037453)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [23, 27, 3] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [27, 3, 51] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4309293) (.fork (leaf 61026049810447) (leaf 96214717030447)))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4374831) (.fork (leaf 35737416622125) (leaf 62125695688749)))) (.fork (.fork (leaf 62126769446957) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4210995)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 55, 87] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4374837) (leaf 65425170161715)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 35738356228151)))) (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 35737953558553)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897)))) (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373)))) (.fork (.fork (leaf 35738356244535) (leaf 69823350956091)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216672815) (leaf 70927023349823))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430859288579)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 802244386511814691661852196868) (leaf 802244386511778662864833232900)))) (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4342085)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4309323)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287149898848545570828)))) (.fork (.fork (leaf 4342093) (leaf 52232238784527)) (.fork (leaf 52232104534031) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 47, 7] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 62129856716879)) (.fork (leaf 4211023) (.fork (leaf 62127843434573) (leaf 831958574674898568059919335440)))) (.fork (.fork (leaf 831958574084535202057401466896) (leaf 4342097)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4211027))))) (.fork (.fork (.fork (leaf 117104230211669) (leaf 64327135043605)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 66528305946709)))) (.fork (.fork (leaf 4342101) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 66526426882133)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 33, 57, 9, 105] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 33, 57, 9, 105] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [34, 58, 10] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882073)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 851768033450251791294591041608)))) (.fork (.fork (leaf 4342105) (leaf 51133398278171)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 68725718605909) (.fork (leaf 68725718605901) (leaf 68725718556749)))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 861672761804897222335639683100) (.fork (leaf 4391261) (leaf 69825364418639)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 866625126424957557949212508190) (leaf 4211039))) (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 61029942616163)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 15, 111] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 54] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 58] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 56631493189671)))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4391271)) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 891386950410702958152473182248))))) (.fork (.fork (.fork (leaf 891386950115555052973120356392) (leaf 70926621089897)) (.fork (leaf 4276585) (.fork (leaf 61030211084387) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 68726792478765) (.fork (leaf 59930564993069) (leaf 62129722662957)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 55, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 70927023743087)))) (.fork (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [51, 63, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555315) (leaf 65428660183091))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 50, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 69827109511283)) (.fork (leaf 66528440377399) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 70927023808631) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 66527500640313) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 43] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 51, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [51, 43, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 44] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997098901595)))) (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 4391293))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (leaf 69826975227967)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808625) (leaf 70927023808577)))) (.fork (.fork (leaf 70927023743041) (leaf 70926889590897)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525313) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 108311358775427)) (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4440453) (leaf 4538757)) (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4473223)))) (.fork (.fork (leaf 4571527) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 70, 98] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 82, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 128106594902153) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113811198713999)))) (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 131405532487823) (leaf 4407695)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 79724190736521) (.fork (leaf 88520417992841) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 117110136283269)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 1000309959160538700495509815316) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 118209782145159)) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4407703) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 88521223397525) (leaf 121508719730843)) (.fork (leaf 122606352326811) (.fork (leaf 122606218076311) (leaf 122606218076303)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [67, 91, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 94, 110] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 123705863938193)) (.fork (leaf 123708011454609) (leaf 141302345244833))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005338427527)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 67, 115] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)) (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4473255) (leaf 4571559)) (.fork (leaf 128105521160359) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [81, 87, 91, 67, 115, 19] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 96218744414351) (.fork (leaf 131403384971407) (leaf 131403384938639)))) (.fork (.fork (leaf 96218475782191) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 4489647)))) (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318390276241)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 133602945179827) (leaf 101717107974323))) (.fork (.fork (leaf 103916265447573) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4440501) (.fork (leaf 101717107728439) (leaf 135802505322675)))) (.fork (.fork (leaf 135801968418983) (leaf 135801968320567)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 136905775063223)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 74] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 75, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 123] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 136901614297257) (.fork (leaf 136901614280873) (leaf 1089462195056333739223231430712)))) (.fork (.fork (leaf 4473273) (leaf 105016045559963)) (.fork (leaf 138001528610971) (.fork (leaf 139100906021037) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 139100905906333) (leaf 1104319288916514748262704726078)) (.fork (leaf 4407743) (.fork (leaf 4571583) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [94, 95, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91, 79, 127, 31] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 4473285))))) (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 114912858284231) (leaf 119311441666247)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 115, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587975) (leaf 128106595147973)) (.fork (leaf 128107668906181) (.fork (leaf 119310502109321) (leaf 128106595131529)))) (.fork (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 123709622460617) (.fork (leaf 136904835801289) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 1134023806189564056888371396682)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 108, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4489675) (leaf 4587979))) (.fork (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (leaf 4587981)) (.fork (leaf 122609439695047) (.fork (leaf 113813078204559) (leaf 131406606491851)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 4407759) (leaf 4489679)) (.fork (leaf 4587983) (.fork (leaf 123709085573325) (leaf 132505178595533))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 122609976631495)))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163730740281207899548793618518)) (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 123709622509781)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136904298930377) (.fork (leaf 122610379350171) (leaf 121510733439131))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 123709890978005)))) (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 105, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 1178595087880760525202285363292) (leaf 141304224555229))) (.fork (.fork (leaf 4587997) (leaf 123710025195727)) (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 123709890961569) (leaf 141302345474209)))) (.fork (.fork (leaf 141302345441441) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))))) (.fork (.fork (.fork (leaf 129208120270947) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 131407277777123)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1208304440598833875863278518376) (leaf 1208304440598833875863278780520)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4588009)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715)))) (.fork (.fork (leaf 129207851638955) (leaf 132507057873069)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127393965)) (.fork (leaf 132507192090799) (.fork (leaf 132507191861423) (leaf 131407411798191)))) (.fork (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)) (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4407791) (leaf 4456943)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 103, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588015) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 135805995344051) (.fork (leaf 139104933028083) (leaf 136905641320661)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 134706483601589)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)) (.fork (leaf 141304224751861) (.fork (leaf 4522485) (leaf 136905775538391))))) (.fork (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 135805995245751) (leaf 1242968575345848894931856703606)))) (.fork (.fork (leaf 4555255) (leaf 141303956185273)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 92] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371))))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 139105067180253)))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 118, 110] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224686305)))) (.fork (.fork (leaf 141303956250849) (leaf 1267728283084220674327277207680)) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 4555265))))) (.fork (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1351717)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 6 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 10 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 13 (by decide)),⟨(Wedge.Fifth.gone h fit 14 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1531963))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1597507) (leaf 1613893))))) (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1810525) (leaf 1826911)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 28 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 44 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))))) (.fork (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 10201686040) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 11678081070)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 50 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 51 (by decide)),⟨(Wedge.Fifth.gone h fit 52 (by decide)),(Wedge.Fifth.gone h fit 53 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 54 (by decide)),(Wedge.Fifth.gone h fit 55 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),⟨(Wedge.Fifth.gone h fit 58 (by decide)),(Wedge.Fifth.gone h fit 59 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 61 (by decide)),(Wedge.Fifth.gone h fit 63 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 11 0 (by decide)),(jointC h 4 0 19 0 (by decide))⟩,⟨(jointC h 4 1 19 0 (by decide)),⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 1 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 1138755) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13825564750)) (.fork (leaf 16107266160) (.fork (leaf 16912572540) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 25 0 (by decide)),(jointC h 4 0 26 0 (by decide))⟩,⟨(jointC h 4 1 26 0 (by decide)),⟨(jointC h 4 1 32 0 (by decide)),(jointC h 4 0 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 11 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩,⟨(jointC h 7 0 19 0 (by decide)),⟨(jointC h 7 0 22 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 26 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 35 0 (by decide)),⟨(jointC h 7 0 37 0 (by decide)),(jointC h 7 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 10201751576) (leaf 11275493416)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616)))) (.fork (.fork (leaf 16912638076) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 11 0 (by decide)),(jointC h 8 1 19 0 (by decide))⟩,⟨(jointC h 8 1 22 0 (by decide)),⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 1 35 0 (by decide)),(jointC h 8 1 41 0 (by decide))⟩,⟨(jointC h 8 1 42 0 (by decide)),⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 11 0 16 1 (by decide))⟩,⟨(jointC h 11 0 19 0 (by decide)),⟨(jointC h 11 0 22 0 (by decide)),(jointC h 11 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (.fork (leaf 113259898847256) (leaf 131951596797976)) (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11677319203)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825761358) (leaf 16107462768)))))) :=
  ⟨⟨⟨⟨(jointC h 11 0 26 0 (by decide)),(jointC h 11 0 32 1 (by decide))⟩,⟨(jointC h 11 0 35 0 (by decide)),(jointC h 11 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 11 0 38 0 (by decide)),(jointC h 11 0 55 0 (by decide))⟩,⟨(jointC h 11 0 59 0 (by decide)),⟨(jointC h 11 0 61 0 (by decide)),(jointC h 16 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 0 22 0 (by decide))⟩,⟨(jointC h 16 1 25 0 (by decide)),⟨(jointC h 16 0 26 0 (by decide)),(jointC h 16 1 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 32 0 (by decide)),(jointC h 16 0 35 0 (by decide))⟩,⟨(jointC h 16 1 35 0 (by decide)),⟨(jointC h 16 1 38 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766)))))) :=
  ⟨⟨⟨⟨(jointC h 19 0 22 0 (by decide)),(jointC h 19 0 25 0 (by decide))⟩,⟨(jointC h 19 0 26 0 (by decide)),⟨(jointC h 19 0 32 0 (by decide)),(jointC h 19 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 35 0 (by decide)),(jointC h 19 0 37 0 (by decide))⟩,⟨(jointC h 19 0 38 0 (by decide)),⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 19 0 55 0 (by decide)),(jointC h 19 0 59 0 (by decide))⟩,⟨(jointC h 19 0 61 0 (by decide)),⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 22 0 32 0 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 100067638165556)))) (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 42 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩,⟨(jointC h 22 0 59 0 (by decide)),⟨(jointC h 22 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩,⟨(jointC h 25 0 37 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 55 0 (by decide)),(jointC h 25 0 59 0 (by decide))⟩,⟨(jointC h 25 0 61 0 (by decide)),⟨(jointC h 26 0 32 0 (by decide)),(jointC h 26 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 37 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14362001475) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16913031292)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 131955086458956)))))) :=
  ⟨⟨⟨⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩,⟨(jointC h 26 0 61 0 (by decide)),⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 1 38 0 (by decide))⟩,⟨(jointC h 32 0 42 0 (by decide)),⟨(jointC h 32 0 55 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 35 0 37 0 (by decide)),⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 116562057658446) (leaf 131955220676686))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2531339)))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 3022859) (.fork (leaf 3088395) (leaf 3285131)))))) :=
  ⟨⟨⟨⟨(jointC h 37 0 59 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 41 0 55 0 (by decide)),⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 0 55 0 (by decide)),⟨(endpointC h 4 0 59 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3530891) (.fork (leaf 3743883) (leaf 3776523)))) (.fork (.fork (leaf 3776651) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099))))) (.fork (.fork (.fork (leaf 4169867) (leaf 20335165456)) (.fork (leaf 20737818640) (.fork (leaf 20872036368) (leaf 21543125008)))) (.fork (.fork (leaf 22482649104) (leaf 24764350480)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 25703874576)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 19 1 (by decide)),(endpointC h 4 1 19 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 0 47 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 7 0 22 0 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),⟨(endpointC h 7 0 26 0 (by decide)),(endpointC h 7 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 38 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩,⟨(endpointC h 7 0 59 0 (by decide)),⟨(endpointC h 7 0 61 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522446864) (leaf 28925100048)) (.fork (leaf 30669930512) (.fork (leaf 30938365968) (leaf 31475236880)))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 34159591440) (leaf 2302099))))) (.fork (.fork (.fork (leaf 2629779) (leaf 3088531)) (.fork (leaf 3121299) (.fork (leaf 3137683) (leaf 3481747)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4137107)))))) :=
  ⟨⟨⟨⟨(endpointC h 7 0 19 1 (by decide)),(endpointC h 7 0 22 1 (by decide))⟩,⟨(endpointC h 7 0 35 1 (by decide)),⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 7 0 59 1 (by decide)),⟨(endpointC h 7 0 61 1 (by decide)),(endpointC h 8 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 31 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),⟨(endpointC h 8 1 62 0 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 25 1 (by decide)),(endpointC h 8 1 26 1 (by decide))⟩,⟨(endpointC h 8 1 47 1 (by decide)),⟨(endpointC h 8 1 55 1 (by decide)),(endpointC h 8 1 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335231000) (leaf 21543190552)) (.fork (leaf 24764416024) (.fork (leaf 26911899672) (leaf 28522512408)))) (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 30669996056) (.fork (leaf 30938431512) (leaf 33354350616))))) (.fork (.fork (.fork (leaf 33891221528) (leaf 34159656984)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3023011)))) (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3481763) (leaf 3514531)))))) :=
  ⟨⟨⟨⟨(endpointC h 11 0 22 0 (by decide)),(endpointC h 11 0 31 0 (by decide))⟩,⟨(endpointC h 11 0 55 0 (by decide)),⟨(endpointC h 11 0 7 1 (by decide)),(endpointC h 11 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 11 0 22 1 (by decide)),(endpointC h 11 0 25 1 (by decide))⟩,⟨(endpointC h 11 0 35 1 (by decide)),⟨(endpointC h 11 0 37 1 (by decide)),(endpointC h 11 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 11 0 59 1 (by decide)),(endpointC h 11 0 61 1 (by decide))⟩,⟨(endpointC h 16 0 31 0 (by decide)),⟨(endpointC h 16 1 31 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 0 59 0 (by decide)),(endpointC h 16 0 7 1 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3530915) (leaf 3743907)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 3940387) (leaf 3940515)) (.fork (leaf 4071587) (.fork (leaf 4169891) (leaf 20335362088))))) (.fork (.fork (.fork (leaf 20738015272) (leaf 21543321640)) (.fork (leaf 24764547112) (.fork (leaf 25301418024) (leaf 26912030760)))) (.fork (.fork (leaf 28925296680) (leaf 30938562600)) (.fork (leaf 31072780328) (.fork (leaf 32280739880) (leaf 33354481704)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 35 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),(endpointC h 16 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 47 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 19 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 19 0 25 0 (by decide)),(endpointC h 19 0 31 0 (by decide))⟩,⟨(endpointC h 19 0 55 0 (by decide)),⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 22 1 (by decide)),(endpointC h 19 0 37 1 (by decide))⟩,⟨(endpointC h 19 0 38 1 (by decide)),⟨(endpointC h 19 0 47 1 (by decide)),(endpointC h 19 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891352616) (leaf 34159788072)) (.fork (leaf 21543370798) (.fork (leaf 24764596270) (leaf 25301467182)))) (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 28522692654) (.fork (leaf 30670176302) (leaf 30938611758))))) (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 21543419956) (leaf 24764645428)))) (.fork (.fork (leaf 25301516340) (leaf 25704169524)) (.fork (leaf 26912129076) (.fork (leaf 28522741812) (leaf 28925394996)))))) :=
  ⟨⟨⟨⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 19 0 61 1 (by decide))⟩,⟨(endpointC h 22 0 31 0 (by decide)),⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 19 1 (by decide)),⟨(endpointC h 22 0 35 1 (by decide)),(endpointC h 22 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 59 1 (by decide)),⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 59 0 (by decide)),(endpointC h 25 0 62 0 (by decide))⟩,⟨(endpointC h 25 0 7 1 (by decide)),⟨(endpointC h 25 0 19 1 (by decide)),(endpointC h 25 0 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 33891450932)))) (.fork (.fork (leaf 34159886388) (leaf 21543436342)) (.fork (leaf 24764661814) (.fork (leaf 25301532726) (leaf 26912145462))))) (.fork (.fork (.fork (leaf 28522758198) (leaf 28791193654)) (.fork (leaf 28925411382) (.fork (leaf 30670241846) (leaf 30938677302)))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 34159902774) (.fork (leaf 2547779) (leaf 2629699)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 35 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩,⟨(endpointC h 25 0 47 1 (by decide)),⟨(endpointC h 25 0 55 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 61 1 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 55 0 (by decide)),⟨(endpointC h 26 0 59 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 26 0 19 1 (by decide)),(endpointC h 26 0 21 1 (by decide))⟩,⟨(endpointC h 26 0 22 1 (by decide)),⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 61 1 (by decide)),⟨(endpointC h 32 0 26 0 (by decide)),(endpointC h 32 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 3022915)) (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3579971))))) (.fork (.fork (.fork (leaf 3743811) (leaf 3743939)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3792963)))) (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4169923)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 31 0 (by decide)),(endpointC h 32 0 55 0 (by decide))⟩,⟨(endpointC h 32 0 59 0 (by decide)),⟨(endpointC h 32 0 7 1 (by decide)),(endpointC h 32 1 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 19 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 0 22 1 (by decide)),⟨(endpointC h 32 1 22 1 (by decide)),(endpointC h 32 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 0 35 1 (by decide)),(endpointC h 32 1 35 1 (by decide))⟩,⟨(endpointC h 32 0 37 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335624264) (leaf 20872495176)) (.fork (leaf 21543583816) (leaf 24764809288))) (.fork (.fork (leaf 25301680200) (leaf 26912292936)) (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 29328212040))))) (.fork (.fork (.fork (leaf 29462429768) (leaf 30938824776)) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 33891614792)))) (.fork (.fork (leaf 34160050248) (leaf 21543616588)) (.fork (leaf 24764842060) (.fork (leaf 28522938444) (leaf 33354776652)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 26 0 (by decide))⟩,⟨(endpointC h 35 0 31 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 7 1 (by decide))⟩,⟨(endpointC h 35 0 19 1 (by decide)),⟨(endpointC h 35 0 22 1 (by decide)),(endpointC h 35 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 26 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩,⟨(endpointC h 35 0 47 1 (by decide)),⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 61 1 (by decide)),(endpointC h 37 0 31 0 (by decide))⟩,⟨(endpointC h 37 0 55 0 (by decide)),⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 33891647564) (leaf 20335673422)) (.fork (leaf 21543632974) (.fork (leaf 24764858446) (leaf 28522954830)))) (.fork (.fork (leaf 30938873934) (leaf 33354793038)) (.fork (leaf 20738375764) (.fork (leaf 21543682132) (leaf 22483206228))))) (.fork (.fork (.fork (leaf 25570213972) (leaf 26912391252)) (.fork (leaf 28523003988) (.fork (leaf 30670487636) (leaf 30938923092)))) (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 34160148564) (.fork (leaf 21543698518) (leaf 24764923990)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 59 1 (by decide)),(endpointC h 38 0 22 0 (by decide))⟩,⟨(endpointC h 38 0 31 0 (by decide)),⟨(endpointC h 38 0 55 0 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 37 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 25 0 (by decide)),⟨(endpointC h 41 0 31 0 (by decide)),(endpointC h 41 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 41 0 61 0 (by decide)),(endpointC h 41 0 7 1 (by decide))⟩,⟨(endpointC h 41 0 19 1 (by decide)),⟨(endpointC h 41 0 35 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 61 1 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 30938939478)) (.fork (leaf 18859556976) (.fork (leaf 20738605168) (leaf 21543911536)))) (.fork (.fork (leaf 22349217904) (leaf 25302007920)) (.fork (leaf 26912620656) (.fork (leaf 28523233392) (leaf 28925886576))))) (.fork (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 31476023408) (.fork (leaf 32281329776) (leaf 33355071600)))) (.fork (.fork (leaf 33891942512) (leaf 34160377968)) (.fork (leaf 20336017528) (.fork (leaf 20738670712) (leaf 21543977080)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 7 1 (by decide)),(endpointC h 42 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 11 0 (by decide)),⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 37 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩,⟨(endpointC h 55 0 7 1 (by decide)),⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 37 1 (by decide))⟩,⟨(endpointC h 55 0 41 1 (by decide)),⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩,⟨(endpointC h 59 0 22 0 (by decide)),⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 24765202552) (leaf 26912686200)) (.fork (leaf 28523298936) (.fork (leaf 30939218040) (leaf 32281395320)))) (.fork (.fork (leaf 33355137144) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 22483533948))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 26912718972) (.fork (leaf 28523331708) (leaf 28925984892)))) (.fork (.fork (leaf 30670815356) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩,⟨(endpointC h 59 0 19 1 (by decide)),⟨(endpointC h 59 0 37 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 61 0 22 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),(endpointC h 61 0 37 1 (by decide))⟩,⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4399639))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589)))) (.fork (.fork (leaf 4243717) (leaf 4276485)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755)))))) (.fork (.fork (.fork (.fork (leaf 39033266823171) (leaf 21441483431939)) (.fork (leaf 21442020302851) (.fork (leaf 39035280089091) (leaf 14844413698051)))) (.fork (.fork (leaf 41233498071043) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 25840603750407) (leaf 43432789794823))))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 668530540958528860065840054278)) (.fork (leaf 61028197326863) (.fork (leaf 4210959) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 48933971894293)) (.fork (leaf 64327134912533) (leaf 17044108140551))) (.fork (.fork (leaf 30238650343447) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 688339999733990172990103502854))))) (.fork (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 4210967) (.fork (leaf 48929945346069) (leaf 48929945346057)))) (.fork (.fork (leaf 48929945329673) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)))))) (.fork (.fork (.fork (.fork (leaf 693292363247137775041065943048) (leaf 4260121)) (.fork (leaf 4342041) (.fork (leaf 698225385127853240133640929290) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4374811) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4243741)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 52228882915343)))) (.fork (.fork (leaf 708149458509379421723259224078) (leaf 4210975)) (.fork (leaf 54428443107331) (.fork (leaf 54429248413699) (leaf 29140078338053)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 30239724199943)) (.fork (leaf 56628540137479) (leaf 727958917284696616160911966214))) (.fork (.fork (leaf 727958917284660587363893002246) (leaf 4210983)) (.fork (leaf 58827026571307) (.fork (leaf 95111044505643) (leaf 95111849812011))))) (.fork (.fork (.fork (leaf 95110776053773) (leaf 95115071037483)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95115071037477) (.fork (leaf 95115071168557) (leaf 95115071037453)))))) (.fork (.fork (.fork (.fork (leaf 742796666782183246296282071052) (leaf 4243757)) (.fork (leaf 4309293) (.fork (leaf 61026049810447) (leaf 96214717030447)))) (.fork (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766)) (.fork (leaf 747768376060085868192602603534) (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558))))) (.fork (.fork (.fork (leaf 747768374289135386171611070478) (leaf 4210991)) (.fork (leaf 4374831) (.fork (leaf 35737416622125) (leaf 62125695688749)))) (.fork (.fork (leaf 62126769446957) (leaf 63225610018867)) (.fork (leaf 757673105447744466510940487698) (.fork (leaf 31339772813363) (leaf 4210995))))))) (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772)) (.fork (leaf 762625470141573763470884896788) (.fork (leaf 762625470141591779518863261716) (leaf 762625470141591779518863261732)))) (.fork (.fork (leaf 762625468075538427215415115796) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453))))) (.fork (.fork (.fork (leaf 4374837) (leaf 65425170161715)) (.fork (leaf 767577834835439090877182820374) (.fork (leaf 767577834835439091427274178582) (leaf 35738356228151)))) (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897)))) (.fork (.fork (leaf 66524816023577) (leaf 70926620696633)) (.fork (leaf 67623924949019) (.fork (leaf 35738222026797) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723570810925) (leaf 68723570745373)))) (.fork (.fork (leaf 35738356244535) (leaf 69823350956091)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 69823216672815) (leaf 70927023349823))) (.fork (.fork (leaf 792339658304644127970357018656) (leaf 792339658304644129069868646432)) (.fork (leaf 792339658304644129070137081888) (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440))))) (.fork (.fork (.fork (leaf 792339655980340863884071403552) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4358465) (leaf 4374849)) (.fork (leaf 4399639) (.fork (leaf 54430456635395) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 802244386511814691661852196868) (leaf 802244386511778662864833232900)))) (.fork (.fork (leaf 802244386511814693861076803650) (leaf 4342085)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4309323)) (.fork (leaf 822053845287203943693542785036) (.fork (leaf 822053845287203942044074016780) (leaf 822053845287149898848545570828)))) (.fork (.fork (leaf 4342093) (leaf 52232238784527)) (.fork (leaf 52232104534031) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))))))) (.fork (.fork (.fork (.fork (.fork (leaf 827006209981051255601953849358) (leaf 62129856716879)) (.fork (leaf 4211023) (.fork (leaf 62127843434573) (leaf 831958574674898568059919335440)))) (.fork (.fork (leaf 831958574084535202057401466896) (leaf 4342097)) (.fork (leaf 836910939368709853920291733522) (.fork (leaf 836910939368709852820780105746) (leaf 4211027))))) (.fork (.fork (.fork (leaf 117104230211669) (leaf 64327135043605)) (.fork (leaf 841863304062557166928214392852) (.fork (leaf 841863304062539150880236142612) (leaf 66528305946709)))) (.fork (.fork (leaf 4342101) (leaf 846815668756404478286534066198)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 4211031) (leaf 66526426882133)))))) (.fork (.fork (.fork (.fork (leaf 48934106603545) (leaf 66526426882073)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769369) (leaf 851768033450251791294591041608)))) (.fork (.fork (leaf 4342105) (leaf 51133398278171)) (.fork (leaf 51133398212635) (.fork (leaf 67626206978075) (leaf 67626341195803))))) (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 68725718605909) (.fork (leaf 68725718605901) (leaf 68725718556749)))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 861672761804897222335639683100) (.fork (leaf 4391261) (leaf 69825364418639)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 866625126424957557949212508190) (leaf 4211039))) (.fork (.fork (leaf 4366867) (leaf 124801482793059)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328209031237) (leaf 61029942616163)))))) (.fork (.fork (.fork (.fork (leaf 65427989127267) (leaf 57731273482311)) (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 56631493189671)))) (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4391271)) (.fork (leaf 66528037642343) (.fork (leaf 66528037642341) (leaf 891386950410702958152473182248))))) (.fork (.fork (.fork (leaf 891386950115555052973120356392) (leaf 70926621089897)) (.fork (leaf 4276585) (.fork (leaf 61030211084387) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 68726792478765) (.fork (leaf 59930564993069) (leaf 62129722662957))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))) (.fork (.fork (.fork (leaf 62129856700463) (leaf 69826438324271)) (.fork (leaf 69826438291503) (.fork (leaf 69826438094895) (leaf 70927023743087)))) (.fork (.fork (leaf 62129856913489) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4391281) (leaf 65428794531939)) (.fork (leaf 67627817787491) (.fork (leaf 64329148555315) (leaf 65428660183091))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727329169461) (leaf 69827109511283)) (.fork (leaf 66528440377399) (leaf 69827109511271))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 70927023808631) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 66527500640313) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)))))) (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (leaf 4301323)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997098901595)))) (.fork (.fork (leaf 69827243696187) (leaf 137997233119347)) (.fork (leaf 69827243630651) (.fork (leaf 137997233119339) (leaf 137997233119323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 68727732084845) (leaf 940910596906454227163330347068))) (.fork (.fork (leaf 4243837) (leaf 4268551)) (.fork (leaf 4292989) (.fork (leaf 4358525) (leaf 4391293))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (leaf 69826975227967)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808625) (leaf 70927023808577)))) (.fork (.fork (leaf 70927023743041) (leaf 70926889590897)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525313) (leaf 70926621089857))))) (.fork (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4571523)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81922811273347) (leaf 108311358775427)) (.fork (leaf 108312969388163) (leaf 960700713901814876047806603268))) (.fork (.fork (leaf 4440453) (leaf 4538757)) (.fork (leaf 4571525) (.fork (leaf 78624276406403) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4473223)))) (.fork (.fork (leaf 4571527) (leaf 92918464454791)) (.fork (leaf 110510650499207) (.fork (leaf 110512261111943) (leaf 92918464454789)))))) (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 110512261111941)) (.fork (leaf 110512261177481) (.fork (leaf 128106594902153) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113811198713999)))) (.fork (.fork (leaf 113811198697607) (leaf 985462537371051437238592258062)) (.fork (leaf 985462536780692576485103419406) (.fork (leaf 131405532487823) (leaf 4407695))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 79724190736521) (.fork (leaf 88520417992841) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))))) (.fork (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 85222151577731) (leaf 85222285795459)))))) (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 117110136283269)) (.fork (leaf 1000319630567095617528907464724) (.fork (leaf 1000309959160538700495509815316) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 118209782145159)) (.fork (leaf 1005262323854377006304043515926) (.fork (leaf 4407703) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4571547)))) (.fork (.fork (leaf 88521223397525) (leaf 121508719730843)) (.fork (leaf 122606352326811) (.fork (leaf 122606218076311) (leaf 122606218076303))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123705863954577) (leaf 123705863938193)) (.fork (leaf 123708011454609) (leaf 141302345244833))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517413499013)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 127005338427527)))))) (.fork (.fork (.fork (.fork (leaf 1044890913106887354177939357734) (leaf 101717107876007)) (.fork (leaf 105015642808487) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4473255) (leaf 4571559)) (.fork (leaf 128105521160359) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))) (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (.fork (leaf 1049828770395719859609753681960) (leaf 136904835539113)))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4571561) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 97318390292525) (leaf 95119232770093)))) (.fork (.fork (leaf 103915460059181) (leaf 95119232573485)) (.fork (leaf 130303739125805) (.fork (leaf 97318390243373) (leaf 103915728511021))))) (.fork (.fork (.fork (leaf 97318390046765) (leaf 130304007577645)) (.fork (leaf 103915460010029) (.fork (leaf 95118829920301) (leaf 130303739076653)))) (.fork (.fork (leaf 103915459813421) (leaf 130304812884013)) (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4571565)) (.fork (leaf 96218744414351) (.fork (leaf 131403384971407) (leaf 131403384938639)))) (.fork (.fork (leaf 96218475782191) (leaf 1064700371882245078263190896686)) (.fork (leaf 1064700371882249584611597336622) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))))) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 4489647)))) (.fork (.fork (leaf 4571567) (leaf 97318524526761)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 97318390276241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 133602945179827) (leaf 101717107974323))) (.fork (.fork (leaf 103916265447573) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668639113206580805684) (.fork (leaf 1079557465521065160616904392756) (leaf 1079557465668652625655669882932))))) (.fork (.fork (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292)) (.fork (leaf 4440501) (.fork (leaf 101717107728439) (leaf 135802505322675)))) (.fork (.fork (leaf 135801968418983) (leaf 135801968320567)) (.fork (leaf 1084509830362490931464203714614) (.fork (leaf 1084492905179650891422031331382) (leaf 136905775063223)))))) (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 136901614297269)) (.fork (leaf 136901614297257) (.fork (leaf 136901614280873) (leaf 1089462195056333739223231430712)))) (.fork (.fork (leaf 4473273) (leaf 105016045559963)) (.fork (leaf 138001528610971) (.fork (leaf 139100906021037) (leaf 139100905971885))))) (.fork (.fork (.fork (leaf 139100905906333) (leaf 1104319288916514748262704726078)) (.fork (leaf 4407743) (.fork (leaf 4571583) (leaf 4596271)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 117111747289221) (leaf 1119166712108040132263515553860)) (.fork (leaf 114912724066501) (.fork (leaf 119311307448517) (leaf 4473285))))) (.fork (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 114912858284231) (leaf 119311441666247)))))) (.fork (.fork (.fork (.fork (leaf 4587975) (leaf 128106595147973)) (.fork (leaf 128107668906181) (.fork (leaf 119310502109321) (leaf 128106595131529)))) (.fork (.fork (leaf 128107668906121) (leaf 1129071441495734758279226654792)) (.fork (leaf 1129071441495734758279360872520) (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800))))) (.fork (.fork (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)) (.fork (leaf 123709622460617) (.fork (leaf 136904835801289) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4587977) (leaf 1134023806189564056888371396682))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4489675) (leaf 4587979))) (.fork (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)) (.fork (leaf 1138976170883397857448144502860) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))))) (.fork (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677)))) (.fork (.fork (leaf 4506061) (leaf 4587981)) (.fork (leaf 122609439695047) (.fork (leaf 113813078204559) (leaf 131406606491851)))))) (.fork (.fork (.fork (.fork (leaf 122609439694991) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)))) (.fork (.fork (leaf 4407759) (leaf 4489679)) (.fork (leaf 4587983) (.fork (leaf 123709085573325) (leaf 132505178595533))))) (.fork (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (leaf 132506252353737))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 1153833264669796396540917596242) (leaf 4407763))))) (.fork (.fork (.fork (leaf 1158785629363652716748094996564) (leaf 1158778375661147563935220793428)) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 122609976631495)))) (.fork (.fork (leaf 1163737994057491022556762914902) (leaf 1163730740281207899548793618518)) (.fork (leaf 136905775325399) (.fork (leaf 4407767) (leaf 123709622509781)))))) (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136904298930377) (.fork (leaf 122610379350171) (leaf 121510733439131))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 123709890978005)))) (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 139103322218701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 1178595087880760525202285363292) (leaf 141304224555229))) (.fork (.fork (leaf 4587997) (leaf 123710025195727)) (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 123710025097375))))) (.fork (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 123709890961569) (leaf 141302345474209)))) (.fork (.fork (leaf 141302345441441) (leaf 1188499817268446144018875940960)) (.fork (leaf 1188499817268455151218130681952) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)))))) (.fork (.fork (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008962797667))))) (.fork (.fork (.fork (leaf 129208120270947) (leaf 127008828317795)) (.fork (leaf 127008828055651) (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4555235) (.fork (leaf 4588003) (leaf 131407277777123))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 132506789404873) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 132506789388457) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (.fork (leaf 1208304440598833875863278518376) (leaf 1208304440598833875863278780520)))))) (.fork (.fork (.fork (.fork (leaf 4473321) (leaf 4588009)) (.fork (leaf 138004750229731) (.fork (leaf 131407411962059) (leaf 138004481728715)))) (.fork (.fork (leaf 129207851638955) (leaf 132507057873069)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127393965)) (.fork (leaf 132507192090799) (.fork (leaf 132507191861423) (leaf 131407411798191)))) (.fork (.fork (leaf 131407143362735) (leaf 1223161534422098876556561989742)) (.fork (leaf 1223161534459014884902752075886) (.fork (leaf 4407791) (leaf 4456943))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4588015) (leaf 1228113899115946189564484649072)) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616))) (.fork (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352)) (.fork (leaf 1228113899115955198964373520496) (.fork (leaf 4424177) (leaf 4456945))))) (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))) (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 135805995344051) (.fork (leaf 139104933028083) (leaf 136905641320661)))))) (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 134706483601589)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 139104664330421) (leaf 1238015001726190974494014079092)) (.fork (leaf 141304224751861) (.fork (leaf 4522485) (leaf 136905775538391))))) (.fork (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 135805995245751) (leaf 1242968575345848894931856703606)))) (.fork (.fork (leaf 4555255) (leaf 141303956185273)) (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1247920940039705221736103870584) (leaf 1247920940039705221737177612408)) (.fork (leaf 1247920940039705221737177874552) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4497955) (leaf 4522489)) (.fork (leaf 4588025) (.fork (leaf 139105067229403) (leaf 139105067229371))))) (.fork (.fork (.fork (leaf 139105067229307) (leaf 139105067163771)) (.fork (leaf 139105067032699) (.fork (leaf 139105066770555) (leaf 139105067180253)))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))))) (.fork (.fork (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224686305)))) (.fork (.fork (leaf 141303956250849) (leaf 1267728283084220674327277207680)) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 4555265))))) (.fork (.fork (.fork (leaf 4588033) (leaf 1089541)) (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1171471)))) (.fork (.fork (leaf 1220629) (leaf 1237015)) (.fork (leaf 1286173) (.fork (leaf 1302559) (leaf 1351717)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 1450033)) (.fork (leaf 1515577) (leaf 1531963))) (.fork (.fork (leaf 1548349) (leaf 1564735)) (.fork (leaf 1581121) (.fork (leaf 1597507) (leaf 1613893))))) (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1794139) (.fork (leaf 1810525) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 1843297) (leaf 1892455)) (.fork (leaf 1908841) (.fork (leaf 1925227) (leaf 1941613)))) (.fork (.fork (leaf 1957999) (leaf 1974385)) (.fork (leaf 2007157) (.fork (leaf 2023543) (leaf 2039929))))) (.fork (.fork (.fork (leaf 2072701) (leaf 2105473)) (.fork (leaf 138000991215671) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 10201686040) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 11678081070))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 1138755) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13825564750)) (.fork (leaf 16107266160) (.fork (leaf 16912572540) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256)))) (.fork (.fork (leaf 100065222246416) (leaf 13087408144)) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 113259361976336)))))) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 117657408552976)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 10201751576) (leaf 11275493416)) (.fork (leaf 11678146606) (.fork (leaf 12080799796) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 14228283476)) (.fork (leaf 14362501206) (.fork (leaf 16107331696) (leaf 16644202616)))) (.fork (.fork (leaf 16912638076) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100065759117336) (leaf 13087473688)) (.fork (leaf 109961363914776) (leaf 112160387203096))) (.fork (.fork (leaf 113259898847256) (leaf 131951596797976)) (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11677319203)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825761358) (leaf 16107462768)))))) (.fork (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 100066832859176) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (.fork (leaf 98967723868206) (leaf 100067235512366)))) (.fork (.fork (leaf 11677491246) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 116559910174766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659421818926) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 100067638165556)))) (.fork (.fork (leaf 12080144436) (leaf 109963242962996)) (.fork (leaf 112162266251316) (.fork (leaf 113261777895476) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))))) (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 136351656640566)) (.fork (leaf 138550679928886) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 14362001475) (.fork (leaf 16107044931) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 16643981379) (leaf 16913031292)) (.fork (leaf 112163608428616) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 131955086458956)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136353133035596) (leaf 138552156323916)) (.fork (leaf 116562057658446) (leaf 131955220676686))) (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2531339)))) (.fork (.fork (leaf 2629643) (leaf 2629771)) (.fork (leaf 3022859) (.fork (leaf 3088395) (leaf 3285131)))))) (.fork (.fork (.fork (.fork (leaf 3481611) (leaf 3481739)) (.fork (leaf 3530891) (.fork (leaf 3743883) (leaf 3776523)))) (.fork (.fork (leaf 3776651) (leaf 3940363)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099))))) (.fork (.fork (.fork (leaf 4169867) (leaf 20335165456)) (.fork (leaf 20737818640) (.fork (leaf 20872036368) (leaf 21543125008)))) (.fork (.fork (leaf 22482649104) (leaf 24764350480)) (.fork (leaf 25301221392) (.fork (leaf 25569656848) (leaf 25703874576))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28522446864) (leaf 28925100048)) (.fork (leaf 30669930512) (.fork (leaf 30938365968) (leaf 31475236880)))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 33891155984) (.fork (leaf 34159591440) (leaf 2302099))))) (.fork (.fork (.fork (leaf 2629779) (leaf 3088531)) (.fork (leaf 3121299) (.fork (leaf 3137683) (leaf 3481747)))) (.fork (.fork (leaf 3580051) (leaf 3596435)) (.fork (leaf 3940499) (.fork (leaf 4071571) (leaf 4137107)))))) (.fork (.fork (.fork (.fork (leaf 20335231000) (leaf 21543190552)) (.fork (leaf 24764416024) (.fork (leaf 26911899672) (leaf 28522512408)))) (.fork (.fork (leaf 28925165592) (leaf 29327818776)) (.fork (leaf 30669996056) (.fork (leaf 30938431512) (leaf 33354350616))))) (.fork (.fork (.fork (leaf 33891221528) (leaf 34159656984)) (.fork (leaf 2629667) (.fork (leaf 2629795) (leaf 3023011)))) (.fork (.fork (leaf 3088419) (leaf 3285027)) (.fork (leaf 3285155) (.fork (leaf 3481763) (leaf 3514531))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3530915) (leaf 3743907)) (.fork (leaf 3776547) (leaf 3776675))) (.fork (.fork (leaf 3940387) (leaf 3940515)) (.fork (leaf 4071587) (.fork (leaf 4169891) (leaf 20335362088))))) (.fork (.fork (.fork (leaf 20738015272) (leaf 21543321640)) (.fork (leaf 24764547112) (.fork (leaf 25301418024) (leaf 26912030760)))) (.fork (.fork (leaf 28925296680) (leaf 30938562600)) (.fork (leaf 31072780328) (.fork (leaf 32280739880) (leaf 33354481704)))))) (.fork (.fork (.fork (.fork (leaf 33891352616) (leaf 34159788072)) (.fork (leaf 21543370798) (.fork (leaf 24764596270) (leaf 25301467182)))) (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 28522692654) (.fork (leaf 30670176302) (leaf 30938611758))))) (.fork (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 33891401774) (.fork (leaf 21543419956) (leaf 24764645428)))) (.fork (.fork (leaf 25301516340) (leaf 25704169524)) (.fork (leaf 26912129076) (.fork (leaf 28522741812) (leaf 28925394996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30670225460) (leaf 30938660916)) (.fork (leaf 32280838196) (.fork (leaf 33354580020) (leaf 33891450932)))) (.fork (.fork (leaf 34159886388) (leaf 21543436342)) (.fork (leaf 24764661814) (.fork (leaf 25301532726) (leaf 26912145462))))) (.fork (.fork (.fork (leaf 28522758198) (leaf 28791193654)) (.fork (leaf 28925411382) (.fork (leaf 30670241846) (leaf 30938677302)))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 34159902774) (.fork (leaf 2547779) (leaf 2629699)))))) (.fork (.fork (.fork (.fork (leaf 2629827) (leaf 3022915)) (.fork (leaf 3088451) (.fork (leaf 3285059) (leaf 3285187)))) (.fork (.fork (leaf 3481667) (leaf 3481795)) (.fork (leaf 3530819) (.fork (leaf 3530947) (leaf 3579971))))) (.fork (.fork (.fork (leaf 3743811) (leaf 3743939)) (.fork (leaf 3776579) (.fork (leaf 3776707) (leaf 3792963)))) (.fork (.fork (leaf 3940419) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4169923)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20335624264) (leaf 20872495176)) (.fork (leaf 21543583816) (leaf 24764809288))) (.fork (.fork (leaf 25301680200) (leaf 26912292936)) (.fork (leaf 28522905672) (.fork (leaf 28925558856) (leaf 29328212040))))) (.fork (.fork (.fork (leaf 29462429768) (leaf 30938824776)) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 33891614792)))) (.fork (.fork (leaf 34160050248) (leaf 21543616588)) (.fork (leaf 24764842060) (.fork (leaf 28522938444) (leaf 33354776652)))))) (.fork (.fork (.fork (.fork (leaf 33891647564) (leaf 20335673422)) (.fork (leaf 21543632974) (.fork (leaf 24764858446) (leaf 28522954830)))) (.fork (.fork (leaf 30938873934) (leaf 33354793038)) (.fork (leaf 20738375764) (.fork (leaf 21543682132) (leaf 22483206228))))) (.fork (.fork (.fork (leaf 25570213972) (leaf 26912391252)) (.fork (leaf 28523003988) (.fork (leaf 30670487636) (leaf 30938923092)))) (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 34160148564) (.fork (leaf 21543698518) (leaf 24764923990))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912407638) (leaf 30938939478)) (.fork (leaf 18859556976) (.fork (leaf 20738605168) (leaf 21543911536)))) (.fork (.fork (leaf 22349217904) (leaf 25302007920)) (.fork (leaf 26912620656) (.fork (leaf 28523233392) (leaf 28925886576))))) (.fork (.fork (.fork (leaf 30670717040) (leaf 30939152496)) (.fork (leaf 31476023408) (.fork (leaf 32281329776) (leaf 33355071600)))) (.fork (.fork (leaf 33891942512) (leaf 34160377968)) (.fork (leaf 20336017528) (.fork (leaf 20738670712) (leaf 21543977080)))))) (.fork (.fork (.fork (.fork (leaf 24765202552) (leaf 26912686200)) (.fork (leaf 28523298936) (.fork (leaf 30939218040) (leaf 32281395320)))) (.fork (.fork (leaf 33355137144) (leaf 20336050300)) (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 22483533948))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 26912718972) (.fork (leaf 28523331708) (leaf 28925984892)))) (.fork (.fork (leaf 30670815356) (leaf 30939250812)) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [35420883269812655394817,281815159004980933183323050757386932226,43893531317140859200334999466348548,29856974738307892275596510602104838,244597423605448176703030374238472605711,249914984625695158228834904699001540628,337644682622688423273183280481670402069,1644360053834124907879560590187592116539415,3644649027684030516660369002524,186104251986542214890497141950568992797,305741587804228498985678562294759821342,186104251986539797038821883895200616479,204715715923834479875035254791665913890,43567507215594198805125342282715176,252573765135816230549585931142220648489,42512821916204311943080085215842346,30830520495764038548345119040770095,206045106109574001498458168018311352368,4536095224758256227553485590577,32886730854116157514563312765433374896712696565813,25151990491887668129870123727786040,40161567950068951842328705229721659,334986226631124635566015799560618381372,1677031144117924932322231948591496663109693,1644360053834124851059899494347431228936254,38944762046103104174287087970193473,22717804196366732980586534314741829,204715716399240931661029344854877540423,4753999269073820604872522731598,3169205089899514502266808701007,139864739920,334986226631124635566015735788138664017,140940972114,145237708883,3644650234838908657026756776020,281815159004971260743622292214492958806,3644650234838908665822849798231,337644682622678749505226878858565652569,24989711405599679413259709092335707,147387617372,42269670743487100654289191162679393,204715715884256666982823381618045620323,149531234405,129667010662,146314006631,139865002088,86177910889,149533528170,164839849635700853642928729359142359147,212692057483959033993285391561339703404,310729357443093595971653742,140938743919,3347527697054309484932488564848,304676315621011081083162737,129667797107,146311647348,334985983202574757716887362800646361205,281811264772426257750606996552715341943,139864215672,3644632100508856551023087980667,16227651028448488187694398508830845,24990355211791360266338923818127486,285803329829589708179498157924395978879,127618220568120133571553620140967596160,42918648374063510722972253082226818,3288099320137791868688260272259,3288099321908733349556975440004,281709381577642519368962181,30506011848043778176203174583111815,3268289863133344097525284802696,26854801702185222375792807223038090,304675872088281061843701899,217629079942496937877180556,47375869029320258097293,34388352219162156208271,1393956765137815488747451103605635253276818,212692057929625910616795628322530791572,3169281252668872079474821173434,265862476112590165051119559366939250972,265862232723678548598829126245079847210,204715715834702797636837746145349112116,281815159004983351034998308820271501629,3169205088866370713557492830559,34401264525765547754731697400451538,265862476172014914599720371987679810030,43162096766047774152942870219264495,24989711368122979023220606944547313,186104251986539797038821883895201075698,2308641084901010426155525582032168899842547,418008580758226780160538753291837894615643702556963854569213268468,751328401830199965595201289394025873053751355124290037,43242750948432238402841872903016951,33207904783999414309369,40242836255903469238386607994999291,29858083935000943687662457752916477,285803329997958015855437189731939979775]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 152622974348886985525644027163726131766161381933833548630548294110766436629820108775562242700087100225821848800986470443304639447967012922227671119891792848997161964713790040921750731629976515924323994075985875116207706972806503038701589858139820116629645904732685863288918219414407775653671106534218159453780489236276751097211823729480831926688322159299613318984692551287440774317164364920590446929692669467795160312684665508111675276546324126587524808963561255265526666514168435396013123812593364245028734312515549718777537879174557134618020078933356792757370359817804222181156629341704303027715334467034698441789311188338862030095394728266271977055768732897440217925820162436983579134612922511211083027110490386538523631157444608196083895189521478245251244774988230291482659051386322229101798740125460678152531252215716861169893076163535761325593838743889580130635888632677362932039178082192398396681627603985480553981204996668932901207860385295951405471984274095388396951018628537209554939745128089764929772431212330431546400490891529216805630642997298888115424038731693322521713660698446998359031440296143128826601028387079041770487609307530878013940300714330415136363617340221819913200465477546697754900983611658057409865769692512930361399642550855523009798386718253014333023405844493442653922279896939322635983353737033565081361496743997031994933057352581843936515001429255888044833222296610024772295447682549050740022607376915056871340943287224999141589162254997254369814027566342812879594502935288067550530336219844876443156728887811517451526831893722329667219098138440752534911956921850917411502415383655712750292099991204657407846970939498954176919813163185739832663162985141675757599338206144153359506670367416711468016877286124199333052063005626707748888754558437651634583575737430923481359621703011220238581565454943844309966724649027677596982430485051068257487556475744901886024444479432929702710516541009149553997936430953325502817169847298990489973305125141374747276489566029635721997477196292926797177382731022551285853556495272720621344665375487855489955929940418684616953495878270147977038648624890315059101811037894840407132527258339370296662822635152327786371245978173575386540914218263746932138460804418303300943232370082801378768742742878166445960887453394546952422380869995295087594259008440359617478996150396735003903016606421408282922460429485144793339109256032970897447099199153009851184910404784988684399408531185231347308006475849226117373713265763000876825618040300558062315269769027784100732362115025755089163358580972604722205372374281349924408445520828743651082894752066265564299007095675960789847483340856283893169248315898078693043056142985205147895978692952665481450392689775902158042453199715919631397452200414087408899777968442287056324374651311735516533883627471325740022783024257243867133131877719096952965864255224732632696617613564122335401336080427081486494362554462072839097985344130859282755980530372109503314835198809793217019620701023137946457206094696597218450076907257315981194836801906910650377264218851955298324633690208151991546050684149765817851760276656743469746441919579696248691116364666147067083773121207480079838337524080072689292619496940109033614811874765897191629579680577152978374766386873408310298235611010896496718)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [41216362200273177273388948142854659,3723878398533908730527130325518,204715715329584574506237204186199101968,265862395022569459364472591800288678427,32454242362093741088905258800255518,4575694797429831507103958143522,25962752089563983969351706162401829,69453588572058931065890000928391208906539073494444008455788594042184201201776641010969389565951349288,2911758289621937579575088452137,2341300881777161219535163002771723456516651,38944762046103104066176506045403693,337644439194159096572332202881644892718,311059879228909325849004238567654429231,34887794776707811614253449079099953,25962752089563983807211123655053876,4952060006904763897976056320565,42594189297145527381072347183256120,281815565128544398711162796566763541050,2994150061967574519789823667248536968906652305735696157817832202774281376628216389,4912455596463820795857493037638,1263261748353746178682265322539703973188178,33816462948592637343812393924947739659887833966867745953149221337928724159660552622677,44542568424457712653901311507501656,40242836246231324181125711494943322,1644360053834124851059899494347431228150363,41945152189828673927506035142103646,3008971449389950943438904082733325064260452724349351831939674381397581529245815391,4660955911744665424254986754827226610749713185441651490810361641831428758357751560712305850819921329714106976,30830976061325863755319076650914406,3268289863133308068728265839208,40242687689799242288995239051301483,30506011848044368562085525836173932,34400779250852148744550678072136302,200727545010068633427437175704557556337,33330795725536205076082528448241859933227232257104711072836268235493998088359250498163,30830530399284353119650679734309493,2911758290802529200292499755638,156866754083247740392089544685880349306,2674044785497858175912212894331,24502874109260193320881697697501821,204715715824799277322554708348766392976,69453588523165589538891203162604683516610158633255906008771398859384076756263147631388682140913242772,5031294213457524220588436394645,265862475865002157194043504385235358360,289791419692923541869961864077247124122,9024291642030057446547504647810871814710634869533399061149,33087962114007989265758349484555155905355916414138382553087091559036034802781484749471,30506011848043778158188776342065827,10544838503802665154547823053070619421558557720623975764648,42837340469862738669863241236419243,43486615319706200879726026239840942,33270087322654151366157049038319860802853642055299520633204448972449057079519473046194,45110475893359959425771834543510197,45434994447018386152554990564086454,138791064247,138791326392,138792374969,138791195322,138790015675,138790277820,138790802110,138791981759,138792112832,138792243905,138792637122,138793685699,41944676733798531495709248820712132,41944914447302065171209562179834565,139867361990,145237447368,145239020233,145236660938,145236923083,145238233804,145238627021,145238758094,145238889167,145239282384,145239806673,32845128502479772808352662971535980206566630547341676192523315133059272017057948373714,32845128502479773131893416746202216042025615559256865112930615007818671767130833687251,146310599381,146312434391,33087962114007988942217595709888920069896931402223193632679791684276635052708599435992,140940448474,142014452443,42918707850803954107855503203832540,143085310685,143087145694,143086752479,143087014624,143087276769,143087407842,43242988661935772078342186262139619,144159773412,144159970021,144160363238,147384931047,147386438376,147384996585,147386045162,147385914091,147385520877,147387093742,148457951983,148461097712,148458738417,148459786994,148459918067,149531693812,149534315253,33816462948592637667353147699613975495346818978782934873556521212688123909733437936375,150606156536,150605435641,150606222074,150606418683,150606942975,34059296560120853477677326663300679523218134821749263393305697889146087195311203685120,34059296560120853801218080437966915358677119833664452313712997763905486945384088998657,42269848960903835281478738002481922,42594367514562262008261894023058179,42270086674409139736314939791774468,41945587930209488362755018442871557,42269611266746657269405941041074950,43487764142570948211683791339721479,44217594224227918884573400583508744,45191149885203199064922868645237513,45515668438861625791706024665813770,44542132587345121000604190248211211,45515688248320401180953658309939980,19148456740462739700920832449975053,45110416416619516040888584421905166,44217990394058842542234905365320463,45516064608692549449367529447625488,156864157677295512735930502871948923665,37191878787283050468114,25963197756440607443559670334100243,40242836246231619887554211526120212,26286993318058866233089087030530837,2994150061967574467133677832969943619947638463900479998370284502499725749472727830,37159692081219635016118158491751191,231768049961595682966046299387485566599760885101413554030193123079016981836993009937814296,32291636424574613711617968346075929,3169281252668908119266956415770,3169281252668872081673844429595,4417277155666058993050818908956,3723878398533908730527935632157,3723878398533872701730916668190,3723878398533908756916214698783,5070913132336882697309108835104,3723869935610413541557664486177,3763492480381300689683561190178,3466348180898894755140371157795,3644650234838872628229737812772,3327698894432680633322242052901,4753961791930654664802058638118,4753999269073784576075503768359,4912455596463784758257938600744,3941850147122770305940413682473,3307908780684068547398021354282,3307908780684086572792720855851,2753282622960706511864854680364,4991683760158784831759117456173,4991683760158820860556136420142,4357848780225334956892925727535,3723878398533908756920509666096,3347527697054273456135469601585,3327718239459457803827758502706,5031297842006212819711761978163,3446541139975180761164048896820,4991675297235325671585865274165,4991683760158820886948710454070,4991683760158820886944415486775,4991683760158820886948711502648,3565412399737351657696087249721,215350837716757361802056456785755214650,215350837716757361801984392577199215419,3565402728330794740662689600316,3288099321908679299764377228093,4555904681762703998716461060927,4555904683533645479585176228672,4753999269073820613670764811073,4753999269073820613670763238210,4575714142308998702819847902019,4575714142308980677426222142276,4753999269073820613668615754565,4912455596463820795851050586950,4912437462133768681051288769351,4892646137688395506226247963464,4833217762395335503453115126601,280485769175771770241790212776003834698,4971874301383395579727426818891,4892646137836059539611008308044,4714380351523042100809141457741,4734189810298395324043813131086,4833217762395335503453114078031,3406956073380423191238185063248,3169281252668908119269104423761,3644650234838908665829293298514,3644650234838908665829292249939,3307908780684086572791647114068,4555904683533591429792578016085,4555904683533645479586786841430,4496476307207549781085215986520,4476666848432160529054062220121,3644649025913053013600563106650,281816538773338265745710202053815702363,29856974740725743464459209144701788,133601450509340172055972434709887325021,305742966938750860027394045238614332254,265862394982951749853871815225852302175,25962722379003041012127721604518752,12332962937225450169641896680100705,4555904684271605314527447880546,40242836246231324739633639013782371,41216391921713714539212265485669220,34401264525766285732600836907078501,30506011848043778176238358955201382,40891843652658051479112226904380263,40891873368057206489992163032306536,40891873368057206489992155247580009,29856964829951874786206165306413931,175400714450346771851381695739424308123924785664877,265862475865004575045682733644121641839,8478221257258530127776689930124738204524459913278678072264539241628510685009145492745441809798001,30506011848043777960030392737829746,30506011848043777960030395153748851,30506011848044368562144912617509749,34888101768912445249870628528558966,244588337076032549033840486641332392823,3308016377443467717803225060229,601687442730022166549385089138755707320086429688402835,281815240302981611722361493741374804903,30506011848043778176203183173145512,38944454997077481061004461380473769,303082807254490927556011996220332708778,38944771949623418457329287430149035,12163153856342387330883731875086823016473211476660699272109,181245115373247317113187939999496747845973966066609,2341300877963929563555027906908830953804722,10544838505996790911257131476999841078901215098407174280116,265862394982955378107340423002442961845,265862476172014914599450145013847561142,281815158995077412869040008558193939383,30506011845625926320801142173078456,133601612976599390349296421338044175296,37321971167508361692587715123876802,285803330275256584802972368094839116740,10544766670267242386942714080437423178983288814222006817733,343615741612568160409747186292697928648,1862167348761152627091765678486926324241353,269067292692314299619303703446733493123626950936662664505409636603529352155767356820820939,2204199261735438736146857927580488011558759720655650235690774269942834616215288393908240257996,1211817838284826833807451493486128418544266443065896922672701560917554076298700998331798929330819371111375,265862395022569459069324686621476656081,265862395022569459364706811967606887378,30506011840787713996911619969029075,2308629782568823610469485178274284269999060,303081428020921273522829946884962128853,30830530399283615249872336041448407,37484250257423127868046414793085912,265863855375867962913309200399693517785,37321812696675042628810070742701019,96427563187681249660379117067344543429179911622976408907060192,372203474579307724337596985681841820642,244591987919657472651178308204752180195,38944762012251852933385782236812260,40242836246231324307301269732037605,253903155390880393487528392234463106022,212690516020836410021178806148493480935,33270087324466273981330192801375969583387650662663791162667511145264533123582852076520,273045878583592592756546761430501817407221382984763696669717494246173038845475548104758252,33270087324466274224033887483467254771034830243960203895096137646889395068185940071406,279013757420510032462411348408263667488426856794331869279003061968890952809625948611154928,50423591114954569970579592573042870668183319845274117007217649,253903155390880393487528392235268412402,1677031144686099795064038543006562897466356,25962752094399687139712835882324981,3186823573231380088581993613313157810327511968283465959486031960268907025519088639]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 31163041952570384073143222623150896844940547909898227274386732557322983142845624053186297171559314471651289627249954240810205913247895471763915078437456685410792964557434410575113153902435192011976048779617275577799520165915368055509147452815009930003952452680883523508935755471721543380298243793220516336448382247288745897747359214173482504738942034622539255670716158119969919079918340442807442206251536775984571951882121563443953359618296808004286099958493121991228682713374370846348491142374241643498837233180443921433422407062210611105508966034571918140550418532205920126274473074396059869073172670106462709524609263389096906054131906888945595243498389426714725897993425112029354600242746033340851415377373248325550565724082107961079111452207907059850311714971045231291765587847587654908202271266096270156931759515031086973966232533922264960998323535288434540238734258932572491558468980190932678184530392969972144311949288554859829807614364730830031034595074666083734685812580563043368141866773505841493773875668466073725135717735620305943986068180580362171454953899348762317875012681950461554849303957648317334670485275002296353574159717073767877105601215222704581290703699810214156110427438901347219141650797388711251267245490508056886863643293273391796717847232749383886281647954894097933804698066368512151305250960199525935627848241492306292195204400725463776773483907730634468454298664829599398939137476146024771285123674640601818320638708543544801445059743853685025279507297437857003147257011343445630188175634698960696420138509414535652061190351767671129654543207180082660998570485459689142638561960879166793552506674220722790780857822630821752396378791028326901066982131670430291097041437249836920377676020227571970103000418337521149278958332967113598230496330000071761125321943824033440122390763669688058813889100663910984967077142257315619506257179585842489139380595830207787313787217144903291082286738094093542097149854279549689136086275931350139199733656785962440421554792702408469251418487495118568676969546789203303000566052807958591379384886124825574547380768046510421684835843404811363432732995062528368466657785620303508035344968576441488158325305782674454009889373392233159053891336061547910097515978514424418306169899716788764836456973502621371991278174489973265668275918211938688447065814527715504906923320728403148222858399353197350316509768916372670392238421645216489785080036045120533705523841956148402503580333912307921250999864306658959771268318145368733003312192816314969026103983527784156548705960796122767084994452588202144814217670082803999851257809120837089697530098017033845848339653611312837624971471672034635476243977700396464055936477651234300367949652361710766381626136247437273754522371958731597439342013699931246943437199705564825804191659993008015438245069624949908966534467670827871983889994126743995517540331258002285655346013484777851750017535911025553813747932524530936242760486541179137782866808589788369210036442287663085161767401770315306679067822020891151348008433988202172810969677497530386231249011121937823941493853779202813856818464091923529960724326827858922292199060864659803532952747058756540836388011702646105439722225132682783030021534659345609018209868781198459310603398570029867373463637823144053075996070726930783176288387186336147403551456764079470982333282437537030353140533975009217566781066124060028442457653868363097578609780223409799218044245305058887110363738336174336106844959436045743173869085832129740215454280953064063894078697767303214358130393220414296433663368428638636779754726456875576123866123725355564619979105168829433565849525604299499299578279830201559213573855667698706180382167508230677422524907134916163743905388868967427324602986315812404590551352492155998661004091131036191138414356037680513521069556782615925037399576130856873723718993350299269311714294472928137936258729040407208096636734405809635858054728765847882065671157261549646972490749645081936184393892238338871420635908121232391316737473278120001441555267950579213723023286033736083227029058938712089662780617807571411909467166132375139022524904295059252567761447823207424989964432997010765546896083460525064394891785284453656042642)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30830530399283615249887734573470745,8478221253777267332094145094838198451817005432288812095458361195237352181036657666533092825240662,8478221255269237004259180073560142030836201005036121338961352399827157807161028763597249626772567,8478221254274590664851997896101043315544659738962461024670128046562888270328250431279150647481443,25962752021863695313050305719440511,279013757420510031689132671545697212293066027941014582253003647138427520086052194243581060,1229744545225148399539608684796559867109553675381133602926079690503340250645019692348677106117552397358216,40891873368057206742228918752416905,26286993318060046824709804441834637,265862475865002155865607695309296112782,36997412994932088985341109347816595,32453885830526723783090145503745173,41216391921715633288841700593538199,37322139533397595678552304642299034,281816538684205374434173162794622653596,34238985495089327422093531833013405,37159860451945310204367207345001631,8478221255269237152494768075038496988906921994828373872908403340591696164430626468267996796687567,40080557161152999676429188917990611,38944732330706457938591391767598294,30830530399282434370021246505751767,32453905642403350847595833979311321,372203474559489802933572223882201470171,4991680133381362016668612302045,4728248039213607473803321072649480717419746526,265862476172013705378482625205320029407,37322139518890485843187749662102754,281815159173344405303593612030386640099,69453588592433269111480346103816419547317484655517984126286246152368113673121564500484622374314448102,303082807254484882779267842521732224232,253903155390880393044860577660962051305,303082807254493345407687254275701085418,40891873368057206490011954241606891,4575714142308980684023291909357,4991683760158820886940388955411,37321971167507623768772758745552149,2994150061967574519789823789848180238177760974403458329842566892273411151316391213,285803329839493228493781202322612229422,3644784427818549221708359275827,2918332036073958453217871385927123748328757,882052314252975424582828020148779294509646996584400318874365531448,10074067314484415689028474345853423859667786415663558300492356792989489188262488843794841763858345754163156283,676059216453744724770723469375464358000972656099637774227487580906612512400827536703831179527993183318660942708348221,38944762046103104048166506657518911,212690516020829156466243086382749717835,30506011840789780032247875438810461,303082807244587407241764982818158679391,30506011840789780518643240049317218,4555925234239507208155616023908,41216391921714895220887385137386854,212690516020836418285482280756957943149,40242836246231619437187652528805232,34401432955729326045929113350575474,4912455596463820727671933408629,40242836246230734317731287641003383,40242836246231324307301269463537016,253903155380974455616898176337311634812,40242836260739172444787531461334398,40242806545342526317202417183528319,40242806545342526317239799772648833,11330096293040006539402480719477573655202960777,38944762012252443247225932884710794,3424326293974403384307774163184236039658754771452746611371006444967308,19148842992262549350840910433326478,99062617487,32846217877172066114978244472973376579322278043060920907258910499870226656150124238224,8478221257258651596468165856280469019923637122891373389506987247302563229920438182275220058412433,2337505251030925999026462627220,343615741612568149783125404800753407382,159521477319078196647846131822777865625,252563623901301425182015823323668026782,337644682622696886934710375181049501089,3644641772358171363418626856355,25962128096455789640779783964759461,285803329829580036330057194135986017703,303083537579696609788990885333387449768,40891873363220765341772897511544233,40242836260739172444772137492321706,1229735796222249267492275511888520484214046416809344380733593727699040710690026234091850636324388074952110,4599945386497918593666474859027483848279128510329008895042382441454802193008430709683860786819903499321684876990586820017,30506001942105612253966901412795826,1229735796222249267491911083614579091495572847096831058404463745673066462366350483828161558912384482416052,204715715923878005484186006542571312565,25962752096817538851017280993007031,212686865177196978851373818865549481400,200727545634048443732645679314963469754,265862394982954168886535065768265520571,303083537579696611560004540344373089724,25962752096817538850997489246410174,157129178440825475785569305188822543174088672089536,40242687689799242252957645939316162,30506011840789780536655439535543747,30506011845625926573000522282571204,17000235350263891347428071026738357480930734023953807400856544659223446364261145908679,30506011845625926572996116450416073,29856945013238510993142506262533578,34400957516636542958292661924271563,17000235350263891347428071026738357480930734209076055555816280993692997624908782769613,17000235350263891347428071026738357480930734029398325271591560074637440087567483803086,3723877189608053087101741962704,29856974738307892383735682780534226,30830530399283615249872344632399315,181245382982185712364823453995543567656016969897431,3723869935610413561348873786841,329669314529122173022133540928552867290,29856964829951874786206165037913563,1287202962679106736687261877917840783126101621098419676,139265927989361797918130757851040624483784574640761936148988473653814803589876777289520606,353584464694173729691511836379152717280,16415090826825700055800632573809323406120719841,568964344695393728546751312845120435882511954063349775763360447702459351430400208345810877701437079950818,25962752021862809743218582783792611,265862475865004573717246933364547753444,281816538684202956582425836142583879141,281816538377193826839723596556755277287,3644650234838872628229469378025,30506011848043778176200975827375594,206045106139284562441307294615890335212,252563705030939839788697532302248220141,269408099157033899893044085076450046244453651451057647,17000235350263891347428071026738357480930734029398325271581656554323157040970244298226,265862232476086909831791068532863112693,28291998286327598018316198655698921704072373669606146732201296879314991052261624911350,30506011848044368562078928765490680,289786957275600183955413381805773592058,350936555684355638941192705867319154172,281815159173344405303521543444453660157,25962742176372263093350481607529982,29856974740725743986942745207379455]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 27460047046564000249660160150421279467162171734139674147850718847691994150954663035214658939588159132583468371146296256536438902890443072256472475950732046503292711515617935857975775639451001321730653980342078242491857816684245041512423373392482555439172393842284906437603504524242593232135278037458227156165797188498112797863043799863995711900403832962967068870689113208335461208009617794128415522986001820195361893903012260800186285962071626507569237976914460988591442519782625358311311866497879930593738183128141018069507885542355924784891898170102522849352212002509614664292814736276705202247634275227746180242832486531634514125067923327553810199093089883677414619973806160312220666721405556078664574872010629893084325040809204982016211977265846463693017842863186582567280346728897111442348571111325260603193056455229432447330689993980784485422833824456561882943860733069713393553723539913266253253760865203137452872636580177604432801616744765447927779240860624780426191473944270767772995183173053144623650917503663086647019472306954296264938491945949548876637915025482064744968647784399679307048459649079868130056181326717395410581637690399930875865332880437657760390698815888759987150080317061818685746501359176064780256157162555121197522871179709700404041213063488373241927707315539222701526507422984661498357970864898268608724816282021474623423085345851573319835002011140636061880442353307951721573356207482820686043268551797044389166078461813668272229575105153439129164897378042254079604302918204707556197088183601837517083321224825595643199640405537093812829745168749280815160882210731113611508909465778625595749709433270755506081664540701767396686214738256000905227612259668771240063707785191791467848351308441295785910678787389604877792375760854117537184081484318256929979337843016812328597486290181534522687163962031183027919578184879376899622343231524371420994646492913519422504137613238056551944532345929407296751598396310307218670688990834751426619011649373610761322400580212093957110022465488534469923197028290632966602594648237349210539324056823486046572397170402049364869792007499332475510604474696072385650046250070492149685375975015325540300165183473353754835412473482071372380513116490246908271175335978447969706733095016289555453786887572261048240106158067995360584309699006172275770131569720768586412814088935086872638754376055894184753228946035610678187274398226586259436273351493456437728865000537751510261091732100733290238935646101818345684067126421603652759319855563519765464407514241036687723912170796212511978214634912186863101129250744476095691276532147591739207156342553882640637923375583016791774319737201211572326568517289379969266878033255532856624185329813080678505473556747578381016795339329782960303405136086686497431057452212848762000942074699346958003298819817765427922675425466838626010439420703872535356053829386662258106862686376394655914957565667077597567682550316716086107500855810606048539287392854444973851280178586324646442399554461314279418933983191889679959333191044509837065561799617074519987710132194028999861542775440470175274474858681543266936902061134370288704440320532125981336212486836644067585461793408241465914342075248343268261690324018192463648478732546853422961048928601432156795495834645916507616339648350308290680416382515333200908161802614104777089099224311804853805730902715277066548885903237953296600685609708)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [17000235350263891347428071026738357480930734029408295049556559618755747937254870881796,25962742176372263093370273354126856,212690516010915964745421141548668556810,22717804256813466701143979221194251,22124680539817591831485038769703506774580434444,206045106109574001941288112178397484557,25962752079892577412450068075025934,25962752096817538760938691644266000,4555904683533627465186666747410,303082807254493345260005092149665469971,3723877190198438993646545802772,212690516010925636152086164764332398101,37322020685109933053746711951349273,30830520495764333570149508827223579,212690515951494842859830994535776785949,69453655358324429754242103618788792154396636368179331631541384288922808544549850317879726027703850526,281816538684202956582497904731738084895,34401432877147376757435356195067427,1043088755224959566147056975147616015550014378650902518013677261295858951195163251540633327148,4912455596463262281318677255725,47597867133761299271933151559149520328150394373845310704478252773717579313,25962752021862366931282220647487031,17000235350263891347428071026738357480930734023962447950825759288649532121591665137208,337644682622688420911333418336500749881,139265927989361797918130757851040624483784574640767389307409177869350615138362636437558843,2308629782568754283408842757536114598483517,204715715834672573900997489475398571582,29857420400348812579478538015905343,10544766659305177198464030754261610592244464140991444031041,30506011848043777960030392468411970,29081207523792423056986959301731648160405952308593344790505228463949544714545742222915,3723877190198438969444136556103,206045106109543777467506034965490144840,303082807254490927555939795688977864265,40891873363218994166107038874834506,38944762012252443193167342312887883,2177945402286097666895687446139895498151500,25151990531790484444603100012156496,107672401642208914668847549764440535324932992090149148984907350,976639172229345439639664678814365544944336649436687800732107260221272579958700553131352657949021883078238,2308639755673024554432259088073268546246242,904040344814216246511890287541567807235314452946589283,38944762012252295673268945161786980,2308629781919647840565619933301245562066533,154929522061197964722051639129158319831460158379622,303082807343626238195071916825347626600,4912455596463658604682418624105,3169272790188170816862733473387,40242687687381390667784777257948780,212690516020814649356425727430185981549,285803329681024812730722144474942051950,24990355211806855621437234998810224,40242836246231324739686416377222769,40242836246231324739686415571916402,329669314529129429085700331937922979444,3644646608061341673967591003765,281815889647099267244372945263656179318,4282249478101933452294198662470003727112935031,40242806535669791468595893700564603,30506011840787713996911622384948860,30506011848043777960028201499235965,265862394982954168886372903193915430526,4912451970867007538901256017537,30994037522090575153807239197202051,34888101777375073651259213396514436,2341300877396022094652780702639967132096133,568963797582306763291770887605380783362379610607304371212609664128624486721392098698880829731041538741894,281815158995077412426246040418568640135,265862475835275876673440246468148991625,3169280052597579674625787303566,212690516010925636151978058582066206351,3723874771756197643273661879954,212690516010915964745421159140854601366,2341300879343272075559443289259857728181911,281815159173344404860799685675424421599,281815159173344406041463374981989930726,2308641080357651632479820136886931633215220,25962762000337853134059480454010614,25963376074217223634033913812227839,40891873363221060687869446086891264,28052081000238313284420952107707582865050856668837639563521052905688274691,30506011848043777960030401059362564,42269383506330724808859309045880583,29856974723800339772459163562972936,2814896166956965548166833973446692259829515,37321971167507623768772767603922701,303084186616802718602122595749840819982,303084186587093367470663023254363707152,303084186616814807565170953410467600146,36997412994931793837440328041502484,4753995645838190642141626111765,206045106109543777319896053580405970710,4536115777825355249546074101527,27422946905149826026989546490664729,37159692092101738334143883918808858,21905774882800077508576728058009371,23853123972658047144816119916893980,26286993318060046896774012997834525,23853123972656866553195402505590558,203386325559850936588295129537867519775,36835133924361464179372770690438944,36672854840491327065958419338991393,25963197755239945819331059543709475,3644646608061449813135206029092,3169280050826692261144004302629,212690516010925636151779867209354745638,17000235350263891347428071026738357480930734029398325271591560074637440087568557807399,17000235350263891347428071026738357480930733942281386311570375721731258691785245071145,41216362206318249093302270859581226,3723877189607836879129082042155,32453915507237153225034192329905964,30994037522091017821621812698257197,5199430377267353556949168985902,5308429557937433653837638604591,5437272044353652465894066198320,32453905642403350847595833983244081,5159845313771883211573554452274,5397655544949697129464526444339,5556111869978225804651614345012,5516497788721093635854842369845,5120233650661538181613068162870,5159816296010221388152397010744,4991680133381109799695511459642,1034939118317706493709492902377986940908647109727772436360013229200453705082739445672605914939,29856974740725743968868964479964989,29856964829951874786153388479780670,34401432943640363051731204000978751,4912447133983047440458673821504,3723877190198438934259764467521,3723877190198438927662693783362,29856905399157844589160423312758595,281816538684205374286563181407927277380,4575714142308980675212971579205,265862475855098636879760462186579236678,265863855375866753692341680591165986631,22124647872710854139793449264175849685822740296,8478221255269358650825400784816354002895065889618693259023142429172631765876485999762632050480969,8478221255269358650807305620265426847448591828493365892669276177135542435611503284952544078993226,265862475855098635551324661907005347659,8478221254274712178004018028228413397082739075070165600916405541672178924402140143305562884937548,35374988619123491063346348387080013,2003795266946496588842850655980383863052110,265862476172011286936547585587996530511,204715715923878000761675388690687989584,22124647882680307497095562130999490004940756817,1287211731421223773748432406832740116984855020166190931,1484759992229295328476936901707767183290829680346142548,147926982212503275611261168638443396983564253457672602769286774188001987234546739815575173714867132245,69453588592433269232978687593359658267971001366815932320658151382362608962072278169678995673269671766,150108559209490457193591929801895640623112387366170188688881909669880604054615062860182499663161071447,1287211731688832716795413882423629771671471279035389785,18724296300861998631030404491708612811488315041128254444048096486132866510362842956465285611657050,21411220025677096173264367155691443862783792987,107672401642208914133645998553317784974322143137744179550033757,46935299484469405148339414996370925884715087912516953595182650448232847199,55635704398676391728992,27422946905149825990960749471700833,26773830569670458164952863059580770,126335341539640237869073282227444318242852528349994689434944724768839287915658069102040931,3169280052007283877461758482276,4728297049179121278206568344148675895746467685,1229735796222249267492275526737951303202681947105404911292279151326744705522119460296153974249610564605798,1436882662589568637706964861968268543740960822934280039,10073614885226209972666459678947853388117772603591674074347897491657312448507425937571073541376368633813931880,1377625204637556255077678711909947422676843,4753999269073820613670762747757,1644360053833817841930156720039256246130542,37159692092102476203906832300873583,16588309264941513633437351247851796936889403364924813059757773862837883063661550712465059813529458,2204199261735438747909863467746124475895641420007000136917428524658775063600173967814292936563,45515688268875829607345478678321012,3644649025912530536666133600118,388070205934956382462777209,16054312505961528946473646956244646139905803103688843586725583823003676401176279535827522492569470,30506011840789337598651277476894593,1211817838284826833807451545370031537364964433771244686797489259457122220738907475947394439410835413014405,139265927989361797918130757851040624483784574640767380666859178946579278524409473277269896,364893450808846872976452720832508139401,337661314198559789241491974128918992779,281815159450642974103518793608595773324,38782482959815115313539482408294285,40242836246231324613532849448195983,41948588736767976602444545603508113,99063207826,101210691475,303084186547469613035870263197219166101,3179184781248341409571515668375,2204199261735438755146869045078386689868827983049994377746802566261310316066272968308863539096,15386922484599894392851713005377554799955073585095926993251754684883975447826445918312185605920687,1269252068551100783196012873192609561510283487569254321,15386816557236001749173477269638187103852354528385172085303015751152944256089471768064509568620474,188919649959316047218194938436121350504180707203009,1882543288761976948608765322692290870039092928513631000151010860587116296703317954,269067292692314299398447820348029209488504815434674212410945518402081964994070136515729348,37403229528711558739343582966585291,265862475865004571503547563730488793036,1644360053834293267727412465343777556862927,68036132011985864136656,29207848483590993956023702987741137,229281433779531369019612594942193112590019740679445200755512462644071206657232933151578075,229802647553952256198650150464960583524474400879524599060820013349090397525982,15386816557236001726939582357227904126707529434569906237912872153577856699653584889455981468588004,82955769829,1882543288761976948607961265137995789067777616964189023315788360684903205341501414,2177945404801116451703865372547618703939559,1140866482088851848545327168315724795771163223399064212479001879942585236665405119985996765160,6214685715358980699450907516256871529460627278944018983559868461881326,1955681867451437012834874927878671717205731557536647271411486888667378005782115641209026779119,229802647553952263431146448780333906030652292214640978980997091496754684631024,229802647553952265841847754312665570004400233355597742127556380082403189200881,229802868733358014958329334159744500066263907851190661277121578759454663907314,229802647553952265841700634740742444673997832040991312445928981126673563391987,229802647553952263430312717328210065486869218153856792407458231476186507646964,229802647742691639771940740114006367230602306847595927489007634701312896538613,229802868733374470405735136999529035530514938651268759054080262307606109362166,1882543290307995109984179799084036761041079356535363829319848420250982960662583287,1882543290307995109984180485695916961756292737208110007076740331712047799213758456,229802647553952263430999329208410780700249890900034549299369692541025058822137,1882543288761976942026746504875301116120889752545692540082963238191035824508246010,228784110543123393506733208485932910470639620244400264901884675917713565449218704424835067,1874199433569333537660362833855688208306902198762202948238381721334773819740730777401798694908,1882543288761976961773203515773003954847731879495520330663528336404200901701015549,4714380351523042100796253968382,229802647553952256198650150463498725075220321471350649656611367955650369296383]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 16089893609909085673491684819203294689967657869823398585247262313231661266331401371005448049493900314013469992028385411198550880558632835905659199992883230123279754448225519821110299882664245205534838118094421245532917949446245129058665978032986650842122505425283410483377027728195232813538113523767686635381469850434057848275108103036791473961536759199014954431793540706642123232818720605711327910016896663774633496827596482872967770059127842139050815528947055222330425435337287054780473705829875475671767458878555745300485339914964453996542305275577362090825640608441411106183712934439130736483903569710967511843095960034600010353292228930497148738028664704774347405011634771312897192955530711126940407918588193172015596029338603806050806760045882694549631752283405525504073416429152257365858394567647040352293483227221583704007654226195039404941797057803534068211680866053912979888791516246876217290549307237352921005294221142185676838362628412719265419442057272571761851670217170053622620117369228788136684197509953879164764267745973124466845163695510394828828082589354024535571274355108622643361577125454174004272707690980832686024018741213923396367546296572750764030446166549663373311224178714046195514345908557159406048497212009426277890744098184700561133970043487688465443623402882130094191544159250314492090360550171567092465609846516247049525486811477384884578885742557839995263546779091178243788575147571913771652575818142241558242522682585887895072047735178541039073602075969997895746661805250686471307771489479698314718828860422485239925213006356256919137185374744608423330296847540281219238392623118247716238418134898289098986518561747025943213628549704367480347126722295102899886282072405025359927665411748088672517534362378972259827448728087548433867471157222248497287058795085524203769845449681603113877136304239017584813909028214159562579184815090933441018644825690204129978578786962790695280228951169460583104698910972006892946542695910978783502374631042449459835921729686561621165185105393790720505309434327933661111045992023608805041534403181034230338552957388970628165647887133662454182855451479521080804736958862785914897567374206146968007539296021885489420985194182571038995889307195813358179269730186094438126948764541373783225748086000647174644477037319475240065748577983752532553575596137820969635363792238175657027760719160205885597464268996132013755566732403765387048824422452898833296631686463641526460934375055070662131538706341037271200580270279315451792033658806536280231980589638492769042329485852618814642203089756576428633104626804601396495514307396185784636591970298323269832781583284938623879760260790122347426532253261704320461225386852934039709401898002091870973969236447118697881537575256792890502825487666728192046157593390173862166235955471477562660021385855794448402230925418180796773716305639153765420841148269063175305844988991564096611620388772735797086065226198879844555080594990413912707261216930209136501603089467498313160491506570209350366798656058371318998694642064615460587445811752918754242426734043878728749852377205839052654669596844617367350919822227954441032973489436978115395238230787605995321201841129443681197651212682748375911463038684375431622055639688799547414242307529172530865006045489635805497064455958792592527749189536384485755098616853059805732795223759490989670129973119873966290133407560793893977314544951945709622697172081340721787397068353638481670179523456149066666620228978668018621265994934522083277004169708494508682817646316195439246564532949329845653142739662265820741212749103834198087355523752111194692003305336239929285141634854353330818837253974875466210468587941804725622182133881501508510216576341751292036953498834034365908375369900424536612161135221331388260829186167558143033178583441916105538274626823417530953853623088871736202866235490374390785569491697740507218764045244026)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [229802647553952256198699199304291979594338477534689469620792181051447698790400,1874199433569333537660362833855689413510435393004909604709950977206725711392976114496425170945,229802647688768455428524818112588027118197930799311673172195222579378978822146,36672854840491326939714692990801923,1882543288761976928861906577283523283208147426275982963522957973081944845158193156,1882543288982859811398785202384470230506674953310946184197716158527756535658452997,252655625905636253419894173994627958309475119118859750544384199572549391854552509542045702,1075203251640242302506521782840462013045799607108452994287487260197158660960763921003816266804206556944391,1629755116409128509252846399011339153622804842876266378453593360177647696819046648678799906824,198944716358548859958093830418867094583990532287410796931061106022816540170943014717888521,1874199433690861503830138629975948874938048784003455906796726546924645583366925701131037841418,1955681867451437012834874927868795676019254850426314978230984608282847427249991417276465158155,228784110543131535358930998472210903441182804066794565037720701181230959112255583719790604,2020866023865453599291902623414189188090259224094754341029719197039489987469220773301469059085,1629755116409128509253508953180657714171078682105537429387213329820403842658056010452479514638,131250397751704542762158298761808244914037248536945093390968134827423727956806373340841415623884412943,228784110557966492166764969478079189247100562109222130136556929547237086527378006693386256,228784110557966492166764961249552066363408482189155039056784946591624198761880829368473617,1955681867451437012834874927867151377352063751954377172023830236718141335616913620794020993042,238730575286162227439314308204015897735377794726106130906059373658468603210895217048164371,1874199433690861503830138629975948874938018851353261924022019811851111072114927322214464755732,252655747329854520711399559130957212314515758713321492143651161652615772202527673968760853,198944716358536194977154096504496720540473672693713481684716661304483061005574501896296470,198944716358536194977234979636310756124399253186683886737609164004483515487068935841912855,246687868492935270649780343761149843174916884535277138770092315822973552406852538819155992,246687868492935270649699463921148464869196737849686117212006722022924394654825193098713113,2020867018694125737163000576091346345290588580469709104430928740108065516839084867020126689306,2020866023865453599291902623414187982886726029852047684558149941167538095816975436206842583067,15421794629679967455156095945326855748521218512230659098874944806610073253819605063708,15219942570055227039433692108060623071422527990930669696598922972137240917877516463180034163087389,8478221254274712178004017254909285094577512281156826550022485792324504530649196145667953538897950,1629755116409128509250085660003082238166798098641916486472430245346874245032624484231366023199,1874199433569333537660362833854042703749580992720047979055824370829791083875097197538450085920,1882347577474686303392859020040641502365018837761590118107354016039766855609315077491620583457,246687868492935270649632060759855838507786604027839054579301568935774417320625468558809122,1874199433569370591128918775046452278144988670972636061724554498298222059055378806780608387107,1874199433569333537660362833855689212643179860630812951531910005837418896061784814586237032485,1857903145758753992511810124527115313562319303161517056993481693041413833310159146082206488614,13350953913623580747804745454883889543138497162766848893457687910542093035913842132044619192997927,131516928048836845250965985954059799116149518938668431304000114979676557811256587936298028774040541224,15386922484599894392851713005323588831689355001620355245302199656611911172303369592607418610096169,1857903145758628006195370461470973284378311260626740542328990233251895016865105295546643912746,417060498474771848393611896290729521819326397766513772467983315478753376213139,265863855385770274006606708392927172833,1032591779732478684439508249260505171175206096454502936124647145471211167947329523090705825055048237947293,50910705380220769889901834373533136162283954064677959122923122895729727906,1032591779732478684439872514515468511868383122427338916366637687388936327456616257873232702544809696532933,15219942570054680626752474820531989286300327420490229792700729735658835096348931019043034685250021,20943820969669555276587995907900416334289398500574342136232573309691212358463990982832573793670595401704819248602904596887765191917410815]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4502777176891890905834592375714298657204557780760469309445146210015761788230335690249270995603480930860140499073793770805994899028326586330480606462005700695447110739851697746596323352568998757908104215055732913443370922044532005494545363904519729987911210113946922918387275349413724291168377630442071398867301344249173792541124137421702596694258986973654258546784723897206989775651131635123859245614184934149057104008606578240157928955964863878449166225420010537394601272478179793207410419691849925379307664490000279071438294187049604719155036093752855991195378210261464975184318951624861196419218982070416305311763462569784784113553079636295874392844270127165510077204560014457885106666268936919031969410908220687768222954129688179673988797001808341550101616439124287235833161007165394020501621878721890507686549145113438883535862734493338875146560832451221701088106789861603683575379852073754371922213189736732818861501109461607550321233312029730455366775553018549636326632839749516193237048317812788773812901912635471295101835561808956486514863770488361145658694434491437730535238990186582181197092130669011468410271374196405164806910888396048038215452414075954978496316434387639549494597287374302658156963903651327689043365288180344829740987206959803002630390282220222363874228151662159259963253038126651084024855241920392522431514782882833393528835428132987095600041378348134847408889730893566267760343615711205967223470600227606948027365259364406287122532513436530941950024244036749755313188072745024573227902836367491760237582715314908306081428898093654454007941185029336223514486303620533928808684112292870499833746949188107967650796335413710496539705505882158551939977920212145511980633212819729049328423235105519225154702423001017495100285748658827546147399961851162829012968345860016471706082136240514187568306495471379644750858682224893608213538434265111730297754445878602562422054020484360125573837579415098831769508173191167812284180922165223919916803803609453660033819496245476473456686756912536604226676215830819730543229131995537435191152526732586960454845177024155755323466102609636221007812355078650111581435559994394856425223610237010681766219703783802130348672499323027452576050864399744896149370302794768348994197793750190064619064263558912049887725211970367971584755579999719912280108791349171081284168954795181184490362265020956592978256580455514293627736586772031053308756092270621963077491947978408514449211794048818300583261423594866925916748739479627272738616524641699887476671579779642048723164339378902928370755172140230772838358040757115532229594577760742417478810483619445063381915199755509063148841982875840842615127349412779217050219235850237339056061446134458161750967699983158996190730032796499425786847699719662509639071346944450372483489959721219088383361542422794620964624193304219404341750575772321491300044731556576336672801634144967947453401128366395876485556565101996010392501368118844873742)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [38944732321035051453756143542737474,30506011840787713942824443169250034,1857903145758628006195370421042572418155366608042656024313230304267033479939804301481982040819,265862475835275876673331959958191184727,34059296560120853801218080438040472150386890806745519872492930077178532826096020757341,27988456271915671404816277437208886296626847827139809870047144690276506184667027839855,1365044001117487929582151035854289045704156441517235058,303082807343622610384487175481714809715,265088706801037818383442466632186297029199980792496353179296565100548631268580417287134068,24989711416489013764852949767592822,2052702877929124645903210152585007542147961,281815159004974887521045105129060309883,30506001937268728167679700815879036,36997413005813602061590875504647037,303082807175255510453650030200640248702,2510060994916229661596928086083300108311429,2020866023865453593863596273717677306415511585676550019228988219953491528598755868071577525126,40242806535669791468595893162777479,2510076947112265028774492483595167000992655,7847281165733071547641704979449485011740911404200826968976,1379929394223109479364013842871753528106829745201093528,229281433779537703277212606118671552267484734316584004762853346150999487444873389655202726,36997412991305459100454209546623912,27988456271916223544524023494649689804423490663149904729465392253810018128013975624618,253903155390880393487528392232583797675,212690516010925636151815924593944468396,9809162813379557668365207738423880430771185112591521815472,2236791837356790530717912754799924519801715041920885721419042370883233012033376562197127764913,150108559209490457193591929801895708027916372506355066247293414416343272415750322599510463183338347442,153395109024460804997003862575598428145088028808075243757949659971502928339519111334847532654469323699,417073197728529355543209274801737589870299990153957840299159421329068475816941,15386816557236001726939584013552664252098696573136855400579386815862044676253413581699312834321391,69298152991048447407829528512504697230840448366975340052079021473062478707706204415830703497779854900885243567103]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 33461608508210197283155117022314928782616430757767521610007135755241752086412395943359886535432894532183866180659552315445245605143317653127724224198376716968592557878979207442930401045645911006935346578128205499149033074341213447485235019140740088053059169628672303816262347609790322044470878985156213276758706674549359399578711422152331529994712579257028367080698084270632521874700529416058524009266617914580886794950568254572441480237514795643310481738453181128691672595891810956243696403535145919617251389734913098640170759727929931745826739750998016539329796377458043355496927676876348269613137506859834614198124893492380472438410335469905736850216361682070128451067644121242889015136955612415346605259908520499965510559430714582077911296942270898384078276579043842522254979810324454304514500329286989812662886595442063297201074233488640030287145170880224139739940036259111445516684892729881832640758218069570695342134195926550657705748326078139026780162094780170861175150964965374516059370515291647465384660274123989053249882001235485888998811187902635143037683734527913020922366848749548208541459345892992533958045821293515473662462733313510847203617260697958662851702000487206551934315961843333869780078647924163893282832712140624498967225419117786549648843367872001282595178369501017713939451962743771150186421692465409031121124907356191430529570071719812397461504210377119145044532211760022710499194301057980417694034766786348516505989915612926744741981509881920434946866556917270786462673513367934187725093994237181771240167187264513167832179010614410110850297353439446711517995635595581574259038516031225738549941519513785191575153146485265553974299035430186737203602165184357159937190199410267176378127993478340499693985555302394360754610361208959223896849870628265443745624590726730148551897888105987368776683410779945653593566570507968184305130906685147746727475109632452666796888871363957917442588350482675050724381873652878842441589150286251886103400070994480949308158899658335089048843009560645330857595239779625768911126045283056097589410073718851867818806363841929594249782800207644346137402229441488855239282068765053497870782728277179475977438506278495213715542670901475888023981369981855860713755412036448737952992095262538988636135531491777087159105100158552628262432958249273675400891133608192443394354526171158886807017038675006278930163513246315190745768857973559015757962952538117659871454846488103303074998664255490023234476387197107462073412783087421285988757364585448342852326052059324969764120638882597614040350973801747052177015391279505278502496751164069522753657333124798416889973281766581001084412205394965756611523214230675505258180049644478070752623502984876905371652280922724523307853061681815299507627342691426531243932432362627651437495813665678648500978231797116692132417939756310090659629533559239715036481981150590146363474499490792910442924821263985067148484397907968019565)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2177945402286117476354167615424755751459975,2341268975356205881830385299460412090522784,303082807224774321836418643356385811617,30830530399284353119635293014465698,40242687687381390649757184340434084,15386816557236365962491159605904783212212519689228686110778860053789859781168303542537970531179693,2020867018694125737162338008442048224208459676465253114847051676324019167729222940407294860465,2020867018694125737162338008442053245889847985809864183478590242457152049613578511634905177266,4912451969686127687807693790442,36997412993723310739679069849525497,30505942508893287263437985714707707,15219942570054680626752474710036636346826804450997625833263558658865582202788724954339038527495553,87771913553172130732586032687982893878269762023422670320073158468311134879425756180257712008687885699,29856974723800044570458016686972292,30506011848043777960028193713593748,29856905399157844156814854253354395,226794817597488770287520803348516633487499457788078797892693058873746341893518310884515228,40242806535669791468611287131790750,29856905399157844138796057965862303,2069001871613459173593639282693170227158432,27988456271915671404816277437208886296626847892474024318867329675244430811566524439975,32454083870705731396463146419363241,139265927989361797918130757851040624483784573168831080624796930493015302569700233792691626,40891873363221060705883835736956331,2901987847258167243321495219650394115612076,25962722369331634455210688206871981,15386816557236001726939582025809268225276785721976924229067518867964884003768355569445125044149687,10142324025361441522929803233074618,8458991859568632265088645091335714457822109505648019499697793021529908231377110691429767922780869535702982087,1032591779732494981725001025652101399507562687117404695854588982170744290687781312131140566303046358900178,15386816557236001749173477270069587388341663172403159187717956668928876066328131348280619120991705,102284041690,126048867998703864828620926651371912919449353673996858945177271086971139736116449602860870012892192223,147921308484704958653081849137870954168516711830266884090002886084435816527621570488812442602529365472,2020867018694125737162338008442054652034250376280714952732754976292062475005163487543746371050,13350953913623580747799317700700890346478017272844566647777065880010891134474492557794248265047532,16554942617142278038837492020112673509083048772824190616813617919637279676058778311745071342951917,126048801236877326147089057765012257402109930066726011187638037387160855321541903850514292934822698480,15386816557235698170082073316533467258494838906346580165057870811837888605271364815636197424602611,1211811276532652481289383715324460464909438496676781932561884258327218325962437420652045916387484730138102,567698887690259537622765958979200394844617166588194572174787439528619860709568363802605246842292298702312461635263999]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1168703664226705762521859611813867912078757554998498030710285398919120667637007588036001414077360002246902915398056025311432241814919826770338442976177332129681996170683175264299641552211750906644121225695395476589632959339037628551212888700134212081317916262190406491977134469127011710547368973085032115334442849078245864881034053242676590617511956903642349783199425244342122915491699581787232635063931494837387640505580328796591566738114274790596302016691616086977804587058960928573443511942573793034957941681659998339395369748802913093039938323932707236311726261400994594395343232966091170960876525527046872384296537452916654935245259526855373693184568239844029285305798008605024344162416556416320130147431377655728456903727014506809207632016752466563063576278659715545491740916244413735874045503960143350234917657355631471897771120772912335896609423047073724113874535204696105434138163371149783622871226889968823692702432272449464229682747647543783547731295276000867416534368747761615038988330830622483655476326330457913220754514441471287353709155322943185094294575554292814418133398310737025979281284913620454642445109109859551619462578128932390205728908549332916839868553272368512533016544288483953628287135217816643290307553415504192841951506763077196614610884107098669838253033494313817570016996269542710652695065943215145249232086464977656449918936589521634353627623282643567615657154481395917668378771332971308913605025218618187054026422493373396732450936550045227419097771137691969757270158586010045255235189455163906680551517805309530451430707110513301117982693903185999168412564007642357452168889323051264288981308180595580210142876974306530642825523852234895251702377950955064300123049655442998620572561863764726959480277827892271975753778717424826303162711854714181947041169424449066691334335883828696277172817129944278677011750518501797538925070107984301305959206978674494311716917219223814440821074207541493625329776569461007239350426106954725141578453547711313828509615395038601569990396222982368615725393230948325106250535576009356639741965272589458339385143549009803883159890128716732803204432987325374053308479262061659967364123091885785317392322001409799302077972151595609881377448363932490569166764121134443126878837276347895814640989207887623828858840486522310524359489104851297434058202551904015880985036871126076762535400817431115239292131581329089708913508889696487633491253586751909890030558010208165156927615926160733760470534609561118638588218106844928910716558626721675529020914140865112881359615419207061479160674911306503886771612315794079736805362905260868135702676768112013452579014704139052312568655512897864112888163777335992889156502678640917924412886779814198235424438566889389545512038197828650432891726278249824855590515491125681527093801745483638667494808927920911705842258790030304480064586268018151869528919513448539376959443234704700049408668835890808056315937863901359773758404248149192124)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [25962742190879372856670636689333774,212690516010915964745403122748622675477,265863855375867962913309200400767262262,4991683760158784831759117426307,25962742118342052648240021454495375,30841751209184112966267701556165714859933620291800224442371440045227723827784677072529,3169280052597579674625787305619,138253991913213185178547718289151762124,8478229413857234100827754871653897556131636344776277743619089933449015362443712568236391117889229,73348596419514594500303,8029210258143395572575752797456063657709018835,8478221253777267487731379998406886943879279039794011096725832255488038099210209506553893289565908,69453588547611017783619982235624160168572040592841926629692734303304296088484539823223061188079361749,69453588547611017783619982236286727817863934716435663192471328746739602549812896932518663513564094166,69453655358316969602042764812679670688006100529830991760487460616665397957229031125174186087022698199,8478221258253298069283215459561264287990110770967323125408856311422464966543408064441403647827672,8808056078457896194248941266169186234943713311067551171676119068490766503159910586785790245128233883103502041,8478229413857051953374360165674751647705190177991009322222743285353394062200689072106003702587098,8478229413857051953369836485049211240576231341965369197551520062726502679302283848098982003842779,69453655358316969602042764812679670671550452060613190371333779750504635758566363387917807446971752156,69453588567981377546964847621989242593072951162192636206476768032888327473411251226080435271612079838,69453588547611017783619982236176299876315285524197206521695344203365517765423542182337281441419861727,72151889094240310346082186468669715139388642339108789318277652877921656772235523323791892145140417316149881052896,38944762012252443301271327436414689,38944762012252443229207136328720098,40080557174451183692190109838810854,1034939117892732841290306259668024651135175220622125867620389741199022936425386725764658994920,8478221253777267487731379998150767450541347961744674453399145764088485227196074067983408992198378,2069755882126168233665907886426305281870686633376066669769139061590753320626077193652908072685,5546274849882225553863759470318,304686056654878271123758831,40891873368057206688117553503117041,24989711411647997950219589423767284,25151990495518135063633940775214838,30506011848044368562083334866083575,72155595399207396127688392840672611538353442332516975029504133683346766981329626555764482946258007752894320844541,30506011845625926320794537317670654,38944762012252443229196140943810303,2308629783948037376709519607059730924838657,8544983082801836604442121327394490189244601987668204106319616726764828786444295757950283212660488,1034939117892732847623459378064114635861664307944456638373442614540424168492553883842966036234,4697654129618955468167419775717030668243322201392368623474559215217243120886222287866458783670679696851443469,8544983083300313352387856458662916617319831581913309214044479159173749900770584712883707549589263,127330170315531441856444292829859120060178216391249799575428500078688392573242748910968593,3723877190198438932060203425563,1021393056021610034744166535098097828184298787724183352945150475499187418254567063369032937097298681798431,1229689317044145825330815818750881007138296267710427443612309388513549125883321719240700205547998277017378,18824324472458768444223765541560101,2069755882126168233668337328108551156331898218933869214877650076628292605489854342543769607974,281815158995071367797147947480680505127,1034939117892732841290306205734967280375325982950855940120669589884872204419173124650649624361,153389435296664975201745351889232924705719029020631643105358543169056782485709316404833267004993969965,1043088755224952147310720660885714304542905226361833844028191168209674151639178002761681215280,1731607910054628720148672131324514646884396338017658025109783526699394924683534517983368453939,17000235350263891347428071026738357480930734209077384783812068327417540661227412528948,11770709232742404134358914809060184441519176388636059836214,252655747329854520711466958997624917274501849271486905085468213679043558334948748430942007,8478221253777267191271964460770157282353740746482471308190657138479560178651054954595683280363321,8544983082802868662117026023452635784017025647333742297959909800597751419508651873936987033968443,2020867018694125737162338008442053245963461649664223853515924177774785268077543927600015482684,4697654129345215379595180642970088237197149023330096696361421966513022721698030517516159565140957230675369796,72151925796942049122553237874192747585910377840012940479643382174170532131439140429133566893366686935224045117254,3733735970368301969457898135368,3742630126797586416883425549441620760748645975001089389082276202066793508385595212,9927283403061051181548086934499899230763615487197142990040644512162497240706764792159560510337421511857020749,38944762012251705233330202360160078,3149774629902527496314742106197138672539903653513009701200253371946278284629122896,125228582215081209937813483882923685700114087348993981035014495991690768663610372418144514343885184849,238730696710378682829127783414493325574564249582912681101710392854040501676271492099743571,38944454997077333360948881503821654,72155595394727085790169468145927551008464853896473499170569752468452082776960038098790117573512972378499448938330,126322207577472715900014568144260196344174343079591288991227069792113291379461090029977577234056617819,40891873363218994148061854039777116,126335341539640238642351972254047011331498061859005053337527927173187285042424799532949341,1043088755224833571687991727746986042341061230513903459303677024895053542596429253572299333471,1043088755224833571687992132146186049600658150519129764598137778528949742919652986125929684834,253153070566262496003800556041696390023248901372696856755174214712750577256589026853920613,17000235350263891347428071026738357480930734013064771659386513828395458930842609655657,1034939117892732841290306205744840307719253219203785755216013692914768619612974603830741278571,2047280961558776777804144056641924014841708,251163777620623349435179027049109106662847076769507465885412358805177939268538893351788398,18824324433768419273541641257099121,1034939117892732836764085494878026446073360786442505066562218701078057802903166373552554352499,281815158925745516080961155106438651764,281815159173334733749390673818695245685,2548182590276177104085420999468133758148470,167499928210140301176461889275188518776,1882347577474686303392858925680828769939546153548390641774431286245737322543434062176297951097,16714508108865358656111707921325947,16714488301824730090027308998467453,1211817838284826842261946564336404454006462652267198968505243823012033417226795083131105888623902797078398,147926982212503276643304023966846246813796133823398896865868280880186497333108229186873346442251476864,2020867018694125744400337437248248279367078749623799237421006031046815721719034261090997903233,8544983082802807953714144853125781378221878622069299692639897935363498372020589527154443833319299,126335341539640238089807835689101269064400616562719316430678258474802969643689611436236676,8544983082802322286491088420858051512745172742342639090930134899834148311601301347516830490042246,8544983082801533062410519303571625594777985586827365481784839722772188256409455976130112727293833,394965892550104072709193865995328665066946675791428719774448525205,38944762041267400769710189517479830,170161630466852544761167226254355079064,170160332283670170573570779131881922458,1043088755224796516407534121629280052497201115749924796398781061572364205917441930958769495964,8544983082801533062410519303571625597590200786924284125035573335905997174490729469453484664823709,7538454632042734230404010680856951630183016440225545192892468351232415365940439447798451332490027570622967162430390562442888880512679479905676725263774261551029,4061289956599886960608984158822377693807746220456171747820613101669577745473478582,285803573664171828623017455461854551991,124681769533888441017592682611814514458966304371339491609925841525295182486087549580380483673827844025,7716972602109674627327856040203275493849210811,1372133491951551531699563201354615676215228,46408252841306608067134711225609735357974847692736,167499928071442651478546424434592325570,1307903432148279707619339714765293804977383631314875433191208165696181667674595591506947579850,1154352777122041941300697570309846831472587,1034940113996385203872715911052157543293160011942093996224958485346802690889684388626729279441,8478221264718500142609534089659059158212899402209407411172433264102644715705368180101349200371670,204715715834702797636837746145348460503,1034940113996385199349365868298793573787033758539798439537216257999184995967080730752704847835,30506001937269171051664865461280733,3179183572912907672899575455714,38182514079275921193707990012680272222056431876433272856852527565576565359840736137777559938883737528738750406629,26043871829302538359198280382488551,1034939119228332536940523936685853249390185078005191814716281706562708674730878294412875014124,47371563053654512607213,16714428880702844391774112766697455,3179279078495198955583523266546,8403947892784703666673666245490229112391261670281866283533589276238358753574036801830347086281946680545878006,8478221253777267346920057302227468793031619752566395311640500319892886216204804807298696398512119,253903155390880393044392170314366689273,170160738040829984087686595748960673787,13732465152881297704364014811889153839608921599601142276092,8807603649199256634043235592205381608922816329585332968405443774951364996001431826266515552905904636492357630,30506011848043778176200983613022207]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 21322225544479951662608735273675443693790191274900454225082392484143943309131244992471938735616206185611625731508318951104388267823917132229755323662842232687515225274338182337337570011682932810924660880511857913842866135817090715667797061743323789682314899354635499273968956352026651993654148846002028220037826620952975598555227483474749656760972031706496930168866123811126008106916965554676582476699821101046705223282740542554237994485971787696246639231889951696264358555274145050188741423439042741334611138982903741274052761928565122310201281027238371913090469184409180747246490397536608540735684764770981164683411140391181909952440245802674378816287101086214437387979618522606983802350905595032737442540714188376038804000567692759039627037814245888259281322099421378715635217461863681825757102612311857828187903595238408086205292553686566416587485957991470768043689484764572411554644860672588766495509388140677017467016831961583972704313388821320320987554519168057246992815040767810868350569832538565835193004805914309292496178755607780032850781547457558803532545326673835669107224173010145132234865443873519311387809357097187278331305610677895922442310134952303798641974192863549532477132464608332683082454239635213743132490864379321324673076139200004683671253163268218779053415432454045302739447669622821463272835102431165044320038634060285502273507393532865287319106415271752170815406875966397534367610267988722692690666142088003456496627196429951736328199314433490376917544226988160484578056177915605733326556975522215083211470648866835956199221319683645136691841771603936494762883391421335326351228230299307164023673192345288469405812686087271672092241144139695532390631238441991327383269919823173006076988861086339131320317272466914737527506977505027482621341058085475495110763784310150491490814550433851500470200387538568659096223521686717327156716940608879311731647104919828409137029951465085247465004267870830853925455375918507488876651247654893842243411933146786179293556449917006703483423159213169276714348276682313165214732096808676530033375961154030064242335160800218046231063476582339994794635869178525045262288736615189571797475808744820656847541797383907536365406347725510182446568184416232398430722871811952098596717957533447707782699123655326950818042060264270147242702883612551429727428785189269560494555564911546647675992172060046656871146731358240510444385974162203524647552210860947384711262364369693735783056082410489327853573069892322881280801112585731098569542857201849817552131538905749463209653263312700218218305388425488322749572832799220289721304515177132101318357928335513809252139999040060825538559934771065577410948673178805119836109406872880190609080808347844304880629608002133202548535630925901369352202893825619935911492581667380351763510386214025224948642275117213430396764709035254302138368084824964845867715684916411166887277797224723498631430165213472147866370000521051959774708911520678742994398583511241165188734978629173262029078204942245760583093234873367925130959879365112436129175301210904611766657303476839363318652538141712828630010957348301047396893518179118721074409794339237947856476421299275568938424869961911824070672577366042106719268499206829015316891862546757588740784251830005059445419011666117081297863440512081692898498393536338036466310982329588655805635610012604503034970574506257614611564146649349507053)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [212690516020836410021160769756261556224,8478221264222026838673248509433442041638997631873095819073463260434692114658037053596000401760258,1034939117892732836766515152236555853828581511494825025934229660074738888012501548640227139588,304676168137035910117040134,170161630466852544761167127295084994567,250569781907624042811965614090527252489,14185323849530489805592386181633072427456793057268393122344651087543584561096473825106766034640911,170160332283670170573570653771986640912,253903155390880393487114028083395928081,19554471393011580143950209517625364,1955680872744240959945857235499724213236775367825490150220415613320408386973279869798244163605,19554471393010546603864521785745432,15219942570054680626752474820464577895475825049953719629695965898083325757514909836939426108284953,4697654129892361825061584076961708787288845617624456607751856251713980332528167730755455052729586602155188257,140912285378089370295122160470866698275,29857747258833801269723975709630504,1121691651504742548364223573884229615886378,1023632800763767467598553512239607051820696841377185007983727081793477158186865495200636899372076682977326,941986672533550431836393777442716497485873,1731606915225889867036481475152675405057609534592544247109836648072012467503452176219323768884,4842031312869344856440752021099654901685429324726216418537448512414848229054713822649162841239250305096860690589419675706,14767376979867085314798589668499518,167497332071614554076065851949775331392,348932653486757012514218377358037033026,38182514090475191950930306381563219893313618044985923739076548254139435631855732233262825398314085461912251899974,591068275459996464105312588417787988329217547294609834238938525076543081093982190104697020586955828958362222792384593,126335402425901581114401355808691701415875408902430628555506460737770588795486457989439571,25962682755250377268998695906451540,281815158995067740428888890052562919509,16815458853089688723569809985718076696085143642,20991059103942352936178160383897960502088537192784903796925355624854933037741062724069125258910389551847378357375345432731743,15421802053943064100879071753769991883234086480658923578346209854564781430318601609312,20122190606767415188096556566323298,212691084086761644380191205749670027363,135573839972,38782482959815115313539482408296549,109644420801013191512871131229942207127139108040556199892948232687751436789351128849500735749149433961,1132574708316795968929658889488231364567149,50623649158974801655411017821867839179282077787405655390822520,5278692396346439946563261833337,25962722379003040868005932969009275,171958921685592350530691239106900698886015483821090576902608190008438233538579448651416563871439277051517252088573513935297290372,697478645482363508601304989680091145318445523114172559,171958756240019701049613087014141773688177695287340069060059896592309842218500891127597084797711688636442473231752662519342702758,1154320875163365297010624036938659954204856,69453588535388801925472240823944173132395137109667819098773237460660069471875064460057025385355911385,5689296981096835770770873980583554281346002716992608411871,718442059592828641352276335136756261724328800235069672,8544983082801533062410518530468165347881090356174712225737225420902047713321978079455343895126256,38483182632078227937405307012502760325836209240152048832135418890550530842146198641953403408006146919195755421957,127330170315531441856444287892341111818895297822437013165840895971122412066724892847382795,70000501414317121797728250069635279978732773462096470662696481436335137039663442258120014354333573392,167496358505978722265632027459172966685,1154352777203310273735715086635880154145063,117294962608751839419677506006768442099928513945896,1034939117892732847620587954994816737520574926839962880219056177247664932105542539719771431209,14273827283148413413031457953532224187858428205,164843095286766981098711048467621617966,249920907941003381356293728587022639412,991017909346091432382776820951292077449526,47375868976516587856183,1034939117892732811434565974215107090131071868467098548363117326474555685870490106759752196408,11539967888985067861641519303331492566074556068455974059848000931590018765811599944489571100739027278469945546739721238456337923930431801,147921308492865038437643832946418527408248168430552056380878221216808889021897760684134161208056062266,4842033775645038851913738630764905923111492594771008913503644111112183996010195162883971076418811447226271226423012335942,1305153123558599692064260925845266685197276701481771335,1154353445468141885176594178883287623147848,9321620589407210900039784348678598071640718126493653769406079094485643784065147729223006525409558133551407434,139172305585575397693324087412968385830923427719798822773661064046783835411030723228291446478115184973,6081636782146215457128494765373020612780455439139133497678,1742410557511275069290526239191369465504079,766340586893949322100293476706426132634330130860876116,212696601199279448834916030362181181781,246687868492935270649632060758650585922762432199724358837016242024377098778615064665006430,422943085929430229801331599084325306256816434526334082901363958112,14273849061219896353097956492674573529309290851,8578357880238647251986671490318332453398153360570070377326404292411089657631535005394289285407081,37930559327922571190634,126335341539640234997582806473025582346922047171480545400177096305196795893519226658890094,206045106198705684769835491971134431599,16415090826825213277970147000060749493430133106,126335463134317128701541309220631896876172548334012941327614929908218831205317362233909641,941997306357437435848475953799987949216138,1075147476746760331226419561650606283598344065087898795221842720439022837147042236064021065577799977378277,281815158895997461464681616620999156201,6302379017122039411460187099460109688922933191180527608306,35039194537513276534575918834838511248693004285111661228590068524714350657782377134550177438645960369228682438365254965633535]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8448975620421424049804508491329327324629379959097104338345588982229608712135983729283585283816043334339862174358589262294372271123988464575296914934207644432007619604170958692068802823981842477545056348654478451924675313899314850849377666186792339261737133927411372625651599330876837035462396811722360825297774513942753020609191072093668281642736999527636416358707699373133091444672668670407695449426273799962444731456228228655381441766757294082582810762372732519587296214556180544974826377804765960547940013586320401097374147899479463162035052027969002450952290628772840728028087027784729473228674700672819921846643324190851785421179400451954776995685315822009590066651552222984308103046657551261678089502103934826283801532614652772569857509207223290090070243270955701980517706399632685778850943018058359199280342125857206751268676750514641180774383511461535370870154894578078329708801370563575847345340355854824208680686718218581251681700270761094468081814311027547433727473373094534579648223390273272665370929938822180054228081905821378106295247968786279815982038493033712019961247926724962350871026460059683003419484598304196184308931169469008840387447223082633758815451321351879067347475086756090351371586713746993009771517392186509903151497223365169097107945706062979518642157927034698628170763253872791832697236082295859910681595693771375607276294459909791888096226121693619846950070938954467603386336777118710932765460535013026168979879788772516138552910841843948366055042590514348098418744281423855563298759468165771188877837727102326380838705916194006605453001458509838058197447551483733809481030690174432623509354658104814729791834952225444203930095853625796902888502619244101241772461383533611577345609465139737445503446340141906153217890830875554787191985900767962944328505666871234456112404032935223088985231864983785760925914510612914682741781198755193386532336023733001103010581181510058342425800969530796090537291575532742791738828365312847292515909254926240846294016160299322644654192477096821731263313135062359849776485366011254592928735317163957624789740078597581913076774654060346936335768102695776159379381956944582413715164405855129541423164372416169485360383779700146485712111179167044763987244725507690639673168171139619046441018592682011855184372673150040808725391632062389800722003499595293834183588618158379576542581736244804854187411089947619661719131794354064395776575720645979286338980701710642050669784733711186600190796998568571664609296517143941182326241760880272147493713828239460690924715564621765284279132064223004913834409642757855683353621949714679769797714074586619537225603694134584719548918561497484624168557875581417368439793079577265356574291385301383962556193017677315229012683602766948877577727387587294434144514248396020868914872232808472781921097359061876117621899775230097926060783632508948559011763963713708103816165533097480671984858702227198737287751257419734029382268700345121944397783236480303198575846436311402541026951644922440019883405664505963816160582495939006808057419289327248517973265385675792487166067002371222043202268416657581533145978851381059235827274643903431593886)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [769331914611892870691342916787028657260519973206893074,769333376113530201594261120471861373543539629139436065,131243521708234492729697040112323498184115159332028418067873553382217664542564807050127176385207312934,11240697265729088385530793521557145443867042345,304683694895006758135669292,6081543993599335139462580708890891181281562057398838665780,573444107652876194872307274004645193283496695684533922952612408443098636461404796531602765499587237519932,742387302418629480360607148948003240980949190365192766,4697654129344914986046899126626772254053893775491501042278832378256188280739903286008051068669224071075045951,315254232085246308890183202210211453781112991486609981030790051660606014572796449341920101992626304532313987904283204,64283603407151257488416447460156789106148316906947662314250823,18912295178803559608198990903968268607707947594,568963797081648130126090383428316172781035260233814115266994912817498960522738995789490251969957527134796,4660951425692861424949955504873562333235295861089969200497826776835974807474816997193649899303138108301746777,1306799945848722326483724630578071373390427,963794653106788587238783150830546634711735,154872262983045312566622359407538512574,4842033775645038854153483372910114572590454554522863153153731231926173595596626120626739228259287947411784548788937532140,69453588510943374834484743679355223087806379646981327490967181092546217671108223178800940007259480843,34388352111407866848025,90622067356071797590697199297899601818310442525467,1075147476746760334210480574787119164836193963289881247761025306535339915761652461187141269018283633386280,963794653106788587245719486901226732036906,315254232085246308890183222589026440645774811736298684350573585335483064649704012407287375232215663113337345119724352,3114405128405215587671587239875708555851561073518678975337,4660951427059959954947547165644049602446558327564849125922875311767625758317694070313997588933868292881359724,72151925796941501675750890831766388947363508801142381441477693643055602876181222020407490082666941962925342040983,38483182627592176467166200053301467760589313900066243105355218359259442035292871185746001628757735674317883155380,2817205722073709755582474985064521634789129752350010005806161937068887423264887574319703542832414465558109853420189527577991919543237,2308643074605293501922235376073682487354311,14538194264754283898127367769121762860754923842110329373365646650865242086412974549592220577342875021678852490904327253100953960525702101,36107298403360396729724892265472273846396455506462582136111864959280350547935698108750584767186759494397806591336033056079959793306389962747218042114240134741337087]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 50256851469452359124677283411370952339766857970276451460769891378023979599804893582008506013701453652239977473575654080102248937525611999872937502999031425747667698023688256770014097214235997437204245092139025125642217836079970781324276465471091822694607959830406385197193833841785392603805987392220286673110821072225434144384662314197125419112451228692675661483587934810821068041139307044616632838914111590111242041819862362785508280547778827795528225663614767464568474742358204973615673058359148751896030954946956787344742593910231150939527016576810372455010585463373048175039415566313762468549047444446787646188108718589965474404560018805117684743864571751328065604801099291516916427556871872276705990534487995130844050215003586596460801936949815941095515595012917495626028039683885298132409741710701389188028815855921873275891606370169799943135800778051948612651085684417571109480736938356848231892632751659929765091109487749980996500478081101328029073291012426357504635512929519381443481591993869887159248931666188859018890368823558398829548400571501478751093227515394994681776140676597250482271117930590444652264723137366627023705043560375227640870063731419884184850965445683093093152142091554779761651809509684000186775913383661711822875948022611732281323282239282061710118544935542469792293541357403052756522770943934520504922084723742285000844132445844336926530050662843707545235986508060442223871934081540489084535483570574125712221872339127575235774038535638801138301109767055575640068178691286352065086174390697030194917060844320637569831782434414037611967104848834572286787788706057193188432693844144111172675585390095366212176991684737623904281950496233091379985871690422133677773858138164195494007236524639440368423918819305206319154779914648303851594067519188110660120765228572244088113835423490582476282862571779685250389819292072956529291688356528146491604416578674767172074040270143485837341132603264074264158052773970321254331489572298731890430523518402025769445841911914255095158758655974215364752826165718051209492567267695670021306862125509251659784499106348574350401439065919802675707363973450736216301481078762170858654012291935396673126769457866254319900807055762342886351622002658568675352913477308714229638427041930803828771707335821708235840595148370055081540859370613603179581480953411813863932894203987554535363112374955956744715181431255318295376788630433182377483058975320640605153078884853354608968999375732456914988522084257265348086647657913962081968256068076468928227015404333446722203974844790166126536762611501492118249990525566697706658765242081486300562770069521609505262942604549500138846137288691421808379243800751263379880220757655297666059932916251137504000088091817576846565217603311914126995401261236379352385885249741314636305671415904154428490205561190436008971999101039273683462901725285073268277741)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [131243588470063516995412554100225413799794962339424910150196173099887677864856599268999102028027798549,1263250449591184176701808762458050636555286,26444801136755219741428619831083854570080111275310536906596548157675400172073429159260452283941991919320300021463518433256481,265105403642622790848270313263656510467315732415890386875641979982186605278171359714223145,34401432907372293261343948778251407,116206172975362227285988637910632274379803652256436392146831422678299350528440956484148738709388797145,131243588470063516995412544146802524853313484507761233419831375774340892651573715070096980336256853215,304683694895006758133310688,25962682755250377268992095346795746,84330440470830190454740528284633283393746121191257174296580259407210183151088016474362238119189499521321014928619,55640010321538466718957,310727143599617568053798127,308709174458575283190893460698625044919097630441456145718889753846045299597905703869610260289303868202583722740300884949894440180,1399400618393750352799647301891772105368823,310727142806984033635149049,47375868976516587595022,2047223800292798198221595229826644418798908,7493747369409863612952449321318152696262075709,508497068560579320986182406007139606679822747765191837109245781320,1719447412003311249637969476584768014572361845084302951936966144470156976014828876,316485544778872437094876539128888123028578240669690186989039945806165310403976139906879750222812367144878175428912515,137397567954553696099398336437160070580997610546564,61388778450202943449889788071177328538086039364998,20991059111330529913282845894833776826234448452887560355083017509524673061642274763136279133781756799629087467153876746511755,4660951427333366295539454077303485126202765844810704044498050675151029665139124575915894140358842840254621127,8478221253777267428414164654397440118664407175468994701983063579739657075940677119982177782080983,3228125138764064909842360585506803705744761233579018287908377005909470787860330979091336141873696095558453087741138806241,224648781046991001590557228534237079023,340176812191502101023373789164398163778533018793528676542865479061937672267254,4023527726223820786282862605540329958205756544340894800256801715897998540538110623646644609432298896153440653121192574750645143744075548977740356044936786389076885960238591]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 14630657834135467098221075820715579782132958750534958247156752432156328384616584096623814388422298901203866277279450908235492724748025063530546643269449372503454953348539946801556119439468376878883487013478812326353303838730669014789595725210113876376345312367302412380876517514306398034122212097653573246221092493071814806671560313354915627678555936212613530243078590511823904474567158014363829670011089346192072334442403740523211234085549356882162327262129806760711743540325507122033418627886864017313282312700199623883868604598104078564163369060771728856653633349340151661202914281251119749726356213651332533665053504836619270448312322064689878048054184639016031493705955776763958192030881200110934008577959655777373715251500532068640329679558627698062846135387951274785461429962037770439177439885196254090905670293071650673587943402310944892797837443340714251694864277141597367538876585127107892443003695475776935551633869027217562532680270318163112486785521165248018031627711470285355302251743101468718932798120138765100014198508405859460606094929770975364668218504926092253160748099578545196823812558278752959322426037105935253166239273855571648394059923154721532339203453918745638446327284840157531242663993605960588484826299684200860515196074407070498376449884788446301194667078505650055661386490071389288167304843318476383835268308673344502559720897105596298237621028165543746085252980491723339134576329305743536168634328534276877859542450329873604270510930389073303258877037083175964471571518577768682969554917271849653032787113983571043936049071071830593790210355115585031941609584405463411237824156987351577282020788152689446588926267253614789182163554367958995481688391912288692520671404873175344716715826215095991430428506594738495739430186261402750330576397711747171996389657919343409105397288155247822050422009566847363694002593845490556577263551130697356440628360362282195836429886046007445259590171653447824426644163322457742607998384858285905792740668674900285946484272934291170365223340549658575552861231513276660958501678822279836798808434056555139863331911617636165043385544636244427095539924222079693423013214242896769261460541232510393374298877266150243792029758081703446292986249037335505659264911719828621375439403833273651152623864924238384040123012345056561637051105824652404263597407444591395338693968800720562350221486361821038670131278453869982607419489433701588400335986645728905062857404633379906151660985294704362150115167404697843996514875955464738938138686270380196176054994052376940489189929468994686740223259273422417052309400722556341784970677267612602920661782901608570484108625900206846819255595769724783334038849955257530566177937082668709789189133170705491395970101396474742591372980956580640540904082699415081845185504508129571866769335613653917286730694272144171831107312151561979193821671459034169663946811828394299221)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [561516770812714043711669380634848616812418901477878330068337022469791788683385967882158461447346908516306243482134046,1399390646506503898248580027377782833030713,310727142806975237542127163,47375868976515513853511,15603942083977311172399521819872634347991599561627735771369818446748782267748743390825,575683852328206625487368524033391023103144439565517210061696364234946782202160333849981684304887075153534,204720584246876503155728288497410025087,131243521708234492729697040112323498184115159013257371483783457759973119192202597263686647189415765633,2307763246357019331863099221634,127330170322959323455878734597339782448969600297713655343447329218637505045989018741253764,34401264525765547754670098979399301,18256159460035093949570041095136902,39665940690084459236971089885005593287105344063352367023021065479297776762606130258918534074643884097591206066310057950291609,591068576128544781727751297693829590375441836970142695908961393719637912770946505789779242525745048796274444776613542,960870468554843087590405362240141636374753388996110012,90623450002274106489331927362997375472878912055012,50623747172829768610675276428849714758742094243497532621367022,25151990502771690035364911351899887,634614708173144301066207566771991271040679429161789171,252570601079918058970196122740383721204,1307903432148279707619339714765293804977383643737639350503882889297864331156319562793369052923,131243521708234492729697030160115613168892704491011113056323477164056785477075913482597351164699846408,223677990558875150698686217,1034940113996222162272726012380783053037229924427920095753115703122709461821584999624317871882,697478645482363502619211111082587784762485428009608972,26527433132853249245963943123824249287296297219969101466912560974338876207444210641952229518461212218101019765491463968892687,3228125139065026985666057796358840776711574121449764739639935452733617583638372940185485185174347464814215968092881790771,1113222590450969269086954765964828684063971985000927294526530609612208955632137361555446135116503760512832,8807608129509527480780424545137644196995735873686034192572929219412295104680232605568297793395838379584759625,4697654129344948360844335330093928158267261617084565996186888678812196760451539027843261267829663600227133265,1774681917084263165001261628206829853944691271858156153330651768085895436103486467735757681485029432850169677547756594076112109283197,1780227256472524998100749398836146898068235022134076729661866702107095909823512180092101430875942258439968434145310776179421329500113,8807608129509527480780424545137644196222659398064757614039366618273081639857646996860302597502937887341127665,10393241725599221924233595068595305114363537396,178639515711164565580113941985298839107029380287252999222692270458085215196901343044474969454902716962624193870015179106270670047061496834047]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 49851885400530706650467138360478811483824485558975061240274225522283325582723920861644239946463484710709293872334038718588887135281772862731757877902810189961392073241716371238209659910217749205238411225600089701050500939066794407600731562406651538431137436104308521337799903149848144983597538748224776178577244247979080346039403147221904277036172011214102331419955410371281940933572378921500090527448738725102934667814306259512786507184836486784365435743835219973398286043952806033655502726750602463099815354800057516858123594606483747826873887060444404616649899028675340051467396809612883287812785348857309307690899105591794468399544767554554516726600908008737936874874512728301399695576296414689639207252164464768008178063547460006066665205770750336760921040260960950450427575889466028943355256364623830330245049155650938674623559577637737589533795982504044542697290295224529833408613258016627082212496745765470004303348143547939740304574383023586673297672418475447970680839163719374014127407815048323995506375265414331269381811089558134058222864386995631515875339708192974857053653143380428221853962132131555347454724194715771744279442608012208187433278129238715054465536534765748769145925958354543465550423399419852202590007898137791942788035733108526565076872680283458615170044805803339796266879168432680144252143464473938676746831328634826365468257783802045494331412413559886663869176699111978536420145569896598468071491581142050164125711547239006502677442849505982664006952511882127285963664997423745506489047850141371904889883314762243150571419946664984131899516620833525474127378647299601754006894682252897441884026736761421787539283475741324625864465938123335229596358938211760089748340800346939804877960624761933230428770399402197423868951736053068570200060124645966082073563062248374569170123352739562285436641241336452716628013907295217278231046157057316737482279038525945162179123721868128544421432897685719610030508090406697518999206501897090152261216189198725969239888923536978305372420371409050341208334498716350620457792008674640623180451376117238817679602146236251368512182119707459470853804635458176604790469478096221758608765731352869760957700246783195170642604127660115493334213073370616922248249086055135081560680517207076031220796191533836369242771688966410541510612657781505484824561110306605594682955326909352784763090771938410043754407848931435782502121724423302486299132311813968080840914043713851069031478533292844196633544611924084231172940662032389637197668688252023556926713314494029881909902557422993297387323295731273283953774280341781550033664274461991385072722817629800768113518621452089575475928924665924615043868045822926568235124400026119196469095242264923891209041613945370225051220977562178722113190799606520756874991640811542474158965940681832530775357932776327076492655998209438823402562865655067003310633296156590965645255838658854450237117)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [8544983083300313352387856458568551863855448198693071040921922635971560114747692003183657239455836,1034939118681993966280397528638350013531697401632123524112618435638924264891054248816114411714,2582562669392993110714807934640185556939342247707318427565497247962216253581495102076362623290501891194103065117584369887,167497332061711025497335213353482365170,131243588470063516995412544145587655726724711916709639196773084353683759858131045483390204888509163804,159157764553696392450763041279497685314826083421571203607926013886014809722063265714415996,4716002118272668675992523009589942143314992715153901573063384373776831496631260094779663108806732837074086375,7992459869064459297506720666433991371442782618375598854282985613498790799321906173146868628618470706551650061046432836218488669858862663327203568127]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 20896457600877343102678761658250494874963261560158142498066797891169939285936739253792121782471006814301020019716136195714232841258106623075797890064898313080041128117349491465649991233209621739207708540626543552092276825261858754175478218128009606362824407043628711272924778156339331153890928441895405657080364567485026574478057067825100256923268475567301529710631423041082259592371252194466308313021440747552826596279679269438951433149632585791872180136252732038462326330823230446997465479100274819572123112181746483318669795759912391118120817691397481015579354715231444626797054506934418488397435897361104703745459339188563360132164282618176870843107989950659714586890506667242620188527022179132726091104777248372999426230223582649346851158094361009565633246113635574538667941127391087773253841390288346022165899471401427482812167803831699191683147363677018357352490210549082195282264151922726150074542199888310606114688228272233636689920779696083277587517291183698936064506385025183271657356675089903517700198388834723619187211774705480415464315095295052496163693755763044425917252408875976348500671623096170614826284547008474252223455983819250358651899744463973230390449506807350373534909517462051683283967960479788150726840424702333366652511313937696315490195253701413831623133777690927812776697320088715316910754512341448601030326643783357024558819194619157792251783824327716930531903601096076976454580191098981401663908776808391433032781511089506841348475061432915596905004495717327705504409184437439917999541605857178711582501621883462685578625695535469798292353090288655361217268193424699817933043640874212647380114865878026133743987608141490171078855502195284906040877681090630211518858255615411788670506592793334456243148667873542386454355287298131710572647418140014841233399518005445558365143681551559654352635063878712300313742490041223649392254814663844554177273550686774151003576185974613608504971754849774784706433753174773716204950494055436861097040819130551473339111423990838101629369791341162743336826152943647039666753186735995888111485070658324210270577849657524655793620538188886156044006047201170188950928866545748316750153413101404457451701426838679674538653406684245743393073933751487121410738196127496961716340940463591946111072642373627222735798862654259368155265820194391093609599871738764678140302801743289760822431605494160050036756706483379232899170600605677367371752284028375983353988097304224503431840453050185485045876541928239860211556442274126595329427868599502852751544142761424287787764483852646813721278770047258768671613735076056795394086769961140521412013253513314453961135643716691640623187281159055676888317327579539290671514775954553734632949844085565841506721053790229022770545911622180880432036056540735854937029105895806352010371222641252)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1034939117892732830431705695597076135245027466400147059802655291027265367527779322418778188631,8478221256761328360042996932504111329930925242689675332106792649150825107697353824014517988862941,38182514110634535135372615270208856146373724242412874158882143537729296973798807608643330594899020883519787346915,4660951427333366295539454077399826859098300008195881304549211395110560836981759753868476961167591675342728181,4660951427333366295547412949054717611441853087440232533828541059781892181691153396724852367356266346006555645,1034939118256998090825561149010356948589781869401641217765467996805376208800126964288539077631]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 348498816811385448049636181198264976174418759106057372467086031853552879002930483432860389143514452231846108494565513847401019436163893797508970867141025551511250250733674694700591383402901438977340479116108373885992090988105702979498104704037596985589482035354147360580710551447108751424669273514247095393547094393291703939709029731320094120021142716784344537122985697046651134809846337547955453713400061918549862231338403018140438429169352427676740852237390128597793756292036473789842820841556776470576588093589090553593520627533285260457933045132585302722429014754649357857997952336933726632855759848757950830955651603540507483174416289880017559848328867056151676376545863129384791504334574067432293160601559574959416828900458810805716903420360749034658268301703476736607353852711810641169475500171114510269758820841084178735613335462353574909864522932770254403336177658642325113639180572920504029993237208567675801349947506421496333459675143818885167326096515603893949137636454172896403305981256175439336795161907195213037914251291576345711645629401634399318084141704011560987366503448121472722173340568179626482959559571095289047689020435662802279185720113317174935615936832278516196901341437101019137222898691988916138408015404978725125811767334329282651260227132284155024794097301974820839907081467404515442510283632335641228901539962855479791044619407044873674397584536359414440524090303410432640008069546312996148049947121635198176252601800864016003322600699173200638330860505164833333773424197417098104548294188227533342170176068721615727869702959541176420600775809954664023353227263786139042113353653193347133766674440301495851891991617689556607884449443024665612862997480525898839982905162970777587536004310993352730465352014228798698146528399859019996174674011496469698182674918463754074102932664067692569202144060472198787169134637969145603174590981269208899538574802274865225228877533710091582775114688998254115297569031818814427475080517219698512646503574414134009570314278579659972073139340730673719093532882590767243956559468589092575968081319237007389057042598466694306055683711317382742640146005896383554563134103741856907623056010540898650252848255700930687457225906430896302146091182246626322862848616511957430424930498146016821102577301898095999517615103595152480872097787926726999303431425746007277093587595270443862725629305503956090861635700126773605999967545518125984466333897126667088967472721564929016914202488109056563062147937751861341151472475049337466504256593726580886637295988633371987414230556744305139965032415072373638728400843672100546040082468482233357845467087357523751088978602886474271970083320274359592580173011452993122601600253838994435159587893721508819864116913781846647902987045152475679353123180585825146978469357426049905361227951270748425314168)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3564773477729068701218099425060728984179385688756535486554891759418228093793873155,13631047040878708231298012071341394,126335341695266617926803180052373556150824841000669297824289770502116907593031463226322270,1629755116409128509253508926212483524233832857227524467222076845362670857148992384175251664223,568963797081648126644463478142517353492562125102973191124756224870869701798456151614234107026089592335735,146525977127231042538583808618966706179886974872962,1034939118256998090825561148987318277260687601205176912691572916704181870743021587732984081846,1075146929833856964441678071066239017329637777594096298597326288744157015737844713666996267185560549961165,942013924790618083885809653324716247100882,238730575130514136033568547800647795648003654932894615734547357806560520468555245420031481,25742734517201072719230321875513992676849029379668878129368819277247995690466876599807]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 85201960194503151348423836244801597917416852088672636011887050430002487898431575571525351497558385931107326166654593685909740974499242845772922246616207975164748603789346428387228994605005221289148617898429794435308594155332488152938486496330924297700448048274074017659331681335175482750647592886252777184634138047375914519648521358203432319485904028595549050428445962042306714546491553298668171494633683259553785992578112580552296620012634985214930339676912456694038069382609570389788045058109064058409965572688030899892051681969781724275020134735352925987192511019109865931873376171942795750794733674552836371312786294388117018507813153773896482335170964988681963214223423602567589060062834204168190038338392272918892388582690362201212967698159523419277906340597034567047727658751412932720386532026605904137513956566600683521432032862214952560245246229313432968566253574910363860570003710787454412729266078517492236964042413369271421582281924145550013663216874125843491564027195281225536875807276776620927784588964961764342178160025015918805629792210771858705315297642581677211374848799497495937959069493165061761175231704760537475136740428999819020439201547014424229753290916787314398447071381943613256899645267489043487300634769110837971948204973934583978596319641743314903705996632972497262485087882878470988172409845872055900814864928155069857422023774573805167311058797345276459676821581568788525749678084683134742926052893553980073095418662300294956695439315863738370168759270742021727775055281744337017606754050585384494033074109086353286614244605913433075168710258567266684572459243847941941715014809676561888853291115342626798523276850909420134176672215659313115977295101599991299660550683168685540045743130962220207080546425013767528434515728008545219472244562910382217514162450100209941251064454679621672660783876835035693461321917663823287246132197838639273845670665491735750424475699887055120010801814935681064462206407524504548751823542702457428526931413897633781995063760249264843354011384827095623967737644126700501413127094311826778997048304011986138331239117042743080519218131004289418809523569002166679851320762814990706226826008997664821750992405463968662455553027125065761955084063314312925904415719229240530267557251277067643729522995328164637305680313741279924989980114744071321818716605605777911067791660660538636350780554061741544080352153207184615773945302062097869601805391249979767939801051860177271694616183661277330772159459689603018361445443469054582273025481692677378218870248603104198084455212472128528025739579424464199759106188296191224673385300711633393545339469122178115776968694561451938278180730554749874343687816137719716026744725618214242580892012784084431013237008724026871207950011420416580884842836622125551198934528809654958945749586411699320652201498)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2308609179291400986568655659588873288691479,126335341539640238089807814295934497291343577687536378394370528231330419871239019874594669,303082807254493345260005144928639528814,9927283403061051112285381626428881649294705857657234543868253609543084963054745698720947163437020972235370356,36997581370494353021875997641027448,2069001871613459173593639282677774916890490,3723869935167637605399876251515,4753999269073694484289868017532,4753999269073784573876213428093,34888131550802225155689387042221951,114988526297925576913199730438395932544,281815159173333524528423154010167717761,3723878398533656487157964779394,2177945402204968030898932367644568360333187,10714344916158707364817630943357286850374726809499837685555805477088761579541234166860961674276740,150108559209490457315186598548556492657689274874291824450719887259441852986910252519997997239459393413,2285680700788818192264453673304274024839882207168976361672105767074668414996492507480966311814,1229689317044145826326008726482847755615324557539605044292201393585075938231962184212100840116051310555015,147926982212503276643304023966846233335468304805400205574515706552928511019518753782220685753794965385,561516770812734203328427106814878399448135804483521593628884843266552432233052149973683187956602675124849359226154890,28052081000238312524249285944805261636888494509372039193119382830014017419,53119264211193750301880956248971140690111281551581619948608272152757022604,2060145019191591904061881331597,30113250372789992206616953820773670136474069165428753137404300248633359216480585527182,2308643078742934771632251278684746157404049,160784092488722312939297649208754659926335821197203,40242806535669791468540917581393813,696978715322273208258412663338382350364566,25151990502776707549752960349843353,25962742186043669560208717403041690,26936109643867417779956117622108060,34059296561932976416443883561101196166659158372179098990469861538790971010684054679454,7780116269235571097651841559809846795416544126718002312296567568056483398979694581616624481774005026034298783,3763488853012987520906568314791,303082726124854930800897401726894878633,135891429498400879685274432228126590854596378855329204921836238134774983908820147920557606856378822575,282480259840127418054408643319870992307,15253317367490944846789895378015606319292841921402539213921478889886012484980460113155991001378743,150108559209490457193703102874200769142527993945141860559123657518029070727026079682835652122983804856,1034939117771301218663340256275962234560898903012610363549064255807712621414043575773464899514,4753995642296361760984998621115,266529037340689135331563949185523003329,211377797268785384159713270826738150448106612052814342345465565006257106652793952528773058,1644360053834075383029894745736218262581188,2911754666534079754208972746693,3683344577108080485331836113709625401821134153054151424131296325442331138545168326,3772272901642339288859333386640114718169222469696033674097678542538779951639310280,303475802705556403893317578,30506011840787714267134203002630091,3288099321908715335158465966029,19472836578329906291484768074739664,23853213104339695100575195242541009,8478221253777267435850191308938735805426773512923254636787373854460277214139459881648700346871763,30506011840789780032247877854736340,12359313232959697640099936883613318500259034920561497354197,1034939117892732812339302341967649252236498782888548390471518124198909753052758887856349491197,329668097426019506030068780454922104831]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 403849525860054691834355169527391198654192127365626195765825364257240300643549740300441579921813925453929930639975026713951097709354797945461717012894849436354771102521190521991166080056536416754463352568385449850508323398361958721008253627874948588682637408198175452147025226017818153270001545189054173643351616565043232289565917534248161897515600457097181768443319797092933977919968267146878701240549325486099960420346026059500630020216675065664735279681029427768633948598413899299080044880539115508708397594932489085926693930595925799436469647837202032640435008233662577350350007789969612861531864613461761692017056135109662399939556197994987420880919240989227719727231767168290224255926250019216128484677528571438020278646397150243120749273019262249987474816526751257837732103474756089809990682641358357814286790394091156075894171472492650146942667937073662032108373118513360129589301489855859591009221329499693552698804860296939754306545507897841964270728759923776326863515540229764202840814838709719328016067182134445320827640518821757809035478396185322204382749450025291924917581546738388101498801052993065978681716232932711087473367606732716069278404482684094439201572270821790971646689162231333488052193969578500480647784381675124172604514824024341493579100686342271363597765602473702359200836865839591922413569128874994670470466926322203506576272183587571331711428742277172107591692904277387417920206147455678970264060644563903024389468211484462906177785148797332965588000776105759745008081602828521530627150647147392315032266593475197604767926174336613859637490673367114749653004912560587949060644903777274119093865169907991053311613596260095187686687959911196516944935585137300972955749267902330790216758964437342456906390333501904343308132223337774180941104218746398137973638127260504162141803967991184339919010433685068496186052135472985489576843451031906302319502920897549991500669865516457176787298174043408264374393806444529268083095004493174555009921091045232405597794354346991577186238439302666975325518037427722609895927076672321282441938522224555818808733789324611531816099732845124828606207454956393443429054558851585542963527635021577822655592868214640801324355798295574597951732505234536272036611704318063376180376859713052094301357346856655115700530578817484930783874120684382871841566368072320058861954415225412169478688536178687205761900660703803595737668448125614126814206501052990540719391959130509892969303076767073137913939717145228883272885311507927878807966354288109531606795098160375724646206577252123841914836722928171083621692486284737249953854048409555776986350353715279852022071080609420515290425425936044365474282918301036049476768815714612469993306746174191002127232973664097690487937236532442909815102479102864466788815933570544522553509947319696379250283996386284818938463950600463263556416673071321242905283921594838563821448638314149716964522588839730111835283120711746684726465000684498721167471876036794433771724935221774665663701756350561650049323713691743462879147757123482053612644097579606951445147481036097306242156013836076)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [126335341539640235108253392482410941119529045183839600210169063814978689950608219948822567,3307908780684068553995091128368,41216391921714895130745019278209073,4061289956378882797805016789105594837631864683725155492246715231151837074711654454,14987908427791193491983169240438849715256569914,24649494113402478169091422246477358618422151348399336217705529167695676224722889617467,27423036036831769076487460338380861,356243407552692432836389369606797602879,4575714142751846661379248828480,3763492480381030438511077404739,26936753373896624423361110571659334,2341300876746955265890076960502016124563536,25963197756447100751516811624722553,175401428183101427229613827673078337083423846740188,36186334530543126292360011998671069,121319354978374359577964099074269142554329829454059,126335402425901581114023886932854106171241415034281102471117086731793804968723082217894124,26287161677905389636427190722736365,281816538654496022417107622021683228910,281816538773337057115110561200664228079,33207904660844987035889,244588093647495969516229758575820845298,568963797382029457683414931538557184408123085400285097406529577476859123092821553530439052863369006657781,252563705030939839641123597313348874489,10397712945570617615941737457233477653778472576532402680062,28291998286327598018316199258300688301193726997841931360137272825141113720808938156289,3268310416200443119517873320195,27098388731363889594327790986178820,204715715834672573900997509266607878407,303083537579707492335030861186820485385,204715715884220399208252957143729352970,2308629783947948232936842063320129469690128,1256606171376208565500532620221379039977763463489819247708092861220726312194009427761946478304439248105748,40891843652660117640569063149842712,34401432941222511394496344577290524,29856945022911245697644836249055521,3644641772357612848886253531427,29856974740725743986936139547652388,29856964834788758746355192672203051,187093619676818545839800549486688065811837476679980,149835152868890094086655786096764526946459503942215069984212417769345111852102257066874479038202753332,1034939118742739422631006964012487969384644475505113623552044769591136944763233294019809358133,348932166708926524136348511668171518276,2482854357758986126367738331466452502589765,303083537579707492335030729228245184838,30506011840789042432707510090346823,40891843652659822492663888360485259,38944762046103104120243892710257036,2482854357028789677329333220856673905947022,15421794621538114623728369931108026703435526307516419254201016753421816080985688748431,158194359307965938592297879484937712017,281811183622982011441178769421579334034,1034939118499831702350685057844428106698680049848627023793088097062814460944287993308347740563,2471961998055001573062166509892607064256916,9321347339181199526631240429395287814607358308013165961870530712442099176502077458640201026309018616546308503,25151990551134626786881976723517848,8478221264719592908694559502367266145778783112161377980314639636429480043095675080956417224585625,1034939117892732848524219558042950936743655997949172547616570273878158406097077891053840871834,44285028887301828653964468745256548110973862067203525158000241146293924253,362782956644776580333620215948338998210471668165596125220327046552381198709151,109371014460404373486023882744807289229361719350864477386675039905042261201573922707588545463760040352,109371014460404373486016497382051319700576655054961307775936443187649930200078747572637893437214011809,109371014460404373486023882745801208108104750683813724801127318918358725651414034259906641927289811362,109371014460404373486016473861783125970857791667413802519265342927124061555375619449062937952769913251,4912451969686253841373817516452,3763492480380742175149576860069,895967350459632627597507669689303133174969771440611148864404548970195696664036220947428007216033055224230,895967350459632627597507669689302580994805653149208982331513494485804481059812903324036399693806249816487,895967350459632627597507662278610415905612007765184608477848175968887984717649423058121496903664372134313,109371014460404373486016473861783125970857791790025419872521664676841163333383067644284765025771565482,895967350459632627597447146555574545872394219552315640362484057107992122917318123242530900289828333662635,895967350459632627597507899422618866967874689796206489171193832039346726635982120484794677470844453761452,895967350459632627597447146555574545993722207680274210924279420721468769168096641920124164237937638224301,895967350459632627597507899420809173861775429646606276777404043527776692702172862820000722493215550321070,109371014460404373485786740545497085497015552836889086912768173094708339812452859633184371449243218351,1861977217711296978367907150620215446660935918058208877818427314004274030411159183418230059440,4991680133380983646120796533169,895967350459632627597507899420809173929180235238561906270683459465816579949524575867253545109753874723250,895967350459632627597447146555574545804989413960360010869204641169952235669966410195278077673290009260467,45191318283739038639238790670102964,10293790752360522592233521236009944272017473559140864104879975764486246808256917454275567540774492611299881397,8478221261237662483628245656983041633659286024206921595498419468220561612628106630617078413406646,993848158881901505218739533760214541955515054213411256,74559916190845350768380721569481315513357168167143328670317524126862366113782667032091297370972912606579991359929,60127351070437190593925648338720740318779033301671517906347921597278000787803734113201087208983123124472760086971,529524585615121253246031570581276442415909205953035037742695591531257239890064158771521508604026394099957883186819517,492584904192550830926330235202142799215844491036763592196510828197289890178304206875147902041345537347275545901117887,529524585615121250238495005141586593694859804725191477137724096097235883113526450526508619316369444666459189609083328,1508705228632775590832511816707015457364425294203859393,4660951427060060087493967317460918834868539882349847867076274914362739314939766012040831409516515345606128066,184168653947468969988454040925238543268977158271427,33055360824656954160609627301463933847487504223725738860296667618706419101789882165216583001005974379369359531629566161433030,4599945386497735098097067879326255485604644890074439198152336641570975296853514557579924717082997274187148021936998068679,126335341539640238973608815558151919518899361336856922408421150842846076092926010656403912,56211246574555922878651726875271248092809378371113953125321083005019107785,109371014460404373485779329853331928898564576856885739968033718138324750297259546465458964769041134026,2024940095818055863459027293743589383662300814624549918032834784988516031912878256936513450443,1263271719916741504847717972698755879940556,18323798731627253075389639868274139245931533317143194331862198632439673415043203607659627606979021,8367632672356052794656280954503424951583787590784373984367705159099171201034268425981135514834653146803352014,895967350459632627597507669689303133174969771440586628935750694748461963111601816000490107390078117589457,4991683760158784831758849028562,303082807254484882779267769953964798419,4150382942556748810062436238366846229323985824367590278264843340476959816160817620,395289557171672594790125063539131715381154474977248800964014355726641301902398398403698247368649216088068813760868835,135893665622060774812548571805654071596320037831070482235644519136408800340662934644272629183244939756,42269779647145509667787327188382189,4287333563724891031048452367559396238781877541017942055044491493426907540533224086866955052058429889159921840734548898300,41944954086775486953834833275761150,26045684242429415809156585540497919]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 80965001373019784098160372666853348401547453608423389369821467383746432579446700738462039322882863733111741807572299186397978581481640920639006480664002004070964132081293422399060659370496520695418330471665809617176948436312682172981099622569836125028204029430679221673377342977027069074512385782448270666667151177022286518036746579828422305691989934253714499267525422328463640140963829238725595506422544235150872704307082444249183167765842417808388443313452449276504409434243608485465589706125383738927314985740542475389534739889047968763130066577238975491897077657449427871497340558710134100393126050378464908353730962215486629552674563313222318971883341206221306620969825396676464280803368691670236686013435995870046284186729289790671688538874339932283584783674525670170175510379894015893358701186827601155520795163859723693532399735720898646631469865168003298302629336005802313458367454123321813950774358706068600938045860016966231830207056658512158026300640981307686878145484562137844905877668255408844986139808092890083438075874453231520981098456279609181389046678838098333407337433855435416843059358890632254322391210214819238727861262778307214509703239514415147281774725937005411397164318945509775434205565638998676344661417994333284018593820578859311931749653655624050973620194087259914557682574216372538182931148494552135855179561512203863350402744583541692547101384456585234410475619870275438498280358566348989434720872341371589708364961671296912513165791990554640058817715551522732822343439215353127580037895036421890518010104745503140945686391472599623600570719676016420743887098269434843659184227695643593479324710763486827231713729723898453115727650331398722400433034277620472319979816880396010792802715050655092798894667971123390451256886756659553747220712080325853678837886505884060534387886817776754263820899369395744148452075950578813883204789215882270740585322246617604784988118083692788209321731857266837755869233283005945268036304376021880007356125626647285676529061833932126967848614179883062725971177396314468092436440735307664901477843591662018962667818915205490877378881104937356905425913346112457278146481026076696429898027296380151345635401072515596173650569822123331657878648164351100630637827191658518413403398114393917016755116556134808150491610353297374080237898634512974798022900423713220682487795498359646428693386633449595674178633173690921452065170530238483148253780121425964516423202905907429528574624026349476770880914945929422258872574777122166972656087105414252219314273221866683207185762528448214391582551060364347292925930256338199501141084363575567125843655438436079466973872872921088365496649806741151727056846780026338695233452547921277753837789990684194771895790472157601440771672811240429248140444667652579251555252340399481539608167433880076361513925710643722095192609246537745239466185542607191482899924552473057812145306194593769976153113600424281046758318760568361869526386308135313853042211667007167301448140867656956041012709988386704438708182072296752951871454264720510639870948227372176488062582016431205880679727452716333685749885022842885465468890297634799887917424810267986257021246943465674305922979916961700721489947877668920814984511506288771246674638618065799712165412799490016864035004282002325009949772108625545186760331029245582414003815144076825161484138132889883620242240204244530393312961985412068732466451937710401239855935870471560)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3238214515426997990217296152866758920232135228273702015586817726465921935023973074275556358067812149789483877452140884482,8578357880239132985905971322821796092081748034014703905089020110464989570486224174077039429661187,30830530399283614961624373072933380,960848545539514261242746006514462271679170319543808526,8385749967575529032544124663183685757628131765834600783788359140140476470913722095237281927871666403818975765,124300603926,1616421186612158891806447443278563904914629642245550619,26045159289359771937200821799137834,10293940816079268530204327648075024806689744507421129054788026465651791218612935120053996782798738068894495279,29856964820279730287382827313312305,24989711411647998040291584386445885,351589567648702632738011704351084687934,2236825158195947890296128932862261094212915452654538432090404730922015364710050315562109121094,7780443272788782220382857426580166790669312198025761881141681010286024411044302845483779752487227724950254151,30506011848043778158188784126800456,5649066897872284212467113313820127606811612574479210577018771207212700849327808221814452527172817437626071105830180205135,1023651119088809696355483967643032049798717234438813100629940296196366679121552277183016988700383576699549,206045106594894862638533492085254566748,64482802993226085842060591751084832306975704864003085291336609,26045664432970640455893765496943593,5890394356696716389032973088936317175820171067739196034904536133871792007485744247536564755388413212339844074,3179176318177092119632185832432,666200294608864600006087925490949047026881962752522441993931108240073522882754737665356451130344536758096997573047282,1307903432148279707619339782170101204836404616350301794269145437876355171303351529160851960819,154933491898738297776333341004646283102277042123768,1646419183812021938541100535471031505487184579485946728925727586861282656924579154793152421742542557674081076626242999073174913862454957802894335]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 178377579799916388008775370484575903049225017189595755935188018727995927537324230612837219074548503262019459350351617981452043795477497780467686515070330422064379070597116099181755081153487238654874388842271349582001130823983356359465115478487152800764451280788017931542858531690797758690668979537150899041045785187317834079863732578645156306771041078514949580371006049120905841044447693315437191290001790574236866251296875384148985870475974923321437199587183481143185951154118561550528836605674690154981276097498394723885487117856010298527612199466018552831887704070777004644239654280839730812518837423451319123101136414173773472417365238565785723218705213816158115306396412756540853051389907089241885245865942655242663216398630321100486068213828281119399150326543098908517763196277502616355255218282953432180320386417794929264762977888060154314526519134748751269354595803391432424589887927050675393441652062115431960323492359643298082658589833253329396627291001603203382268886722615324541281681773438168364610666697280855718508131920292689423507319476846171869772519384632857242838769083563980623875140507982466125378920617731892393796073300170646952618974908148340134428920182147728206373518509451571330710324464773505209817218891356954069733644176879637726150675736873601277050639014844042967018740008136191755031899019737055894956694463710785838142923091992325300880209517462556699130608020565706961599702500361604638232250213970856331879303949337981842290901906334744449104732847649643485198675494676091302781612758607273936262230067697194394904599023921383824733871749696417036487649594537792542643007882123893747634544355948898328874332493982360093330801278332111233322065863728983881156340688158663748658652570133131927367484148264264838123356175867276851291991791086542301745266043328571333700741062976177770548388145109207545861073287205110019442229102761542425493430855502231970520212805250108673657214232258540789182121866435674367909227022489751985770024423735280478965867971219458590510379680261802529124871396076188514533268078752210233592590030466451055115650034660172416721445996693448594221577405558389838893509601310952450729841932093469348758110076129515180136482533641547565452138013044942401993890561650443618290593337226364985014977241892351246975032415420708969569759462155072305419226904031360181573417569197879681396356799790237280473333626218885976409144338712786760114645984009295366473712919971456418316345787930520221616719524917114426632793167153517633145521751998107461614965754804951304921615550860326917221480275806515146409082015815314534886589065514677388308065257567105329705892552803772839168906329778606417235935331400871654347458909112290661905768792012746504524829193269792346126609387633804713449507952939555045569790401580961399910667470486766023976662803801595785725244052504610575847044636931215023839931407027598)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [87771913553179093379697947821657040368838586260392997652108327008678080519103366742089820889103316182,719027515827643132966485899821340552163956140818391964680326969078925697091416247214656431584349440292307,15253590331804896873863040097799398042032948751808931704113054470672236842367564643478928175412699,1377623211525818473254259446807673843529183,3179247645981311094084354618856,1727566162776370919973708344571122037476686573078337358152013200116980816120762859633951028722,18912779772795202365275066039038771942425605620,366255501154570226386329629782492513325555202008892589341736585960326399500544715489985526005426631502220670300921835630278850047]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2743737700227704353147745352307211561663351059462516182695046101669470938768873886030884378776152220412593986499939008888572448624225874536046806864174663296069842492259400593844043435737444424432919429829967334471093429894851842369723146426323771307634249942525640184333276342007170576971852811408654418341413552498487300173061187878057654893228007677173439244597411663586993525378319339788111548927818824407190258070776282273414519886901721352992430971755566865165005284370293726058282472288718738763550768297408076649750214157702601691521826616801548338897166718970368781037631671764619633341254545727586635797135089702359430462136389153812357904546395115750138082608997802755851488745035800697860341841799517406521669619689558432836154624852158363729703361411462007943867329119626757884495100111126545911343963663469835526744412699414786807743305756862626092639015685325690719442841579345139743838222442521649329292309654697508212942820680601359572336041131771386124703728816304444642355405457721758268063980162026150759043842948099278290432634398325617708541841463009357638912392549612961409202830593355491670004833686272666038618825369556201390359053755929583882401188993204386013364395695705959903330728438570998428225694310427536146909117587624558720077130337270676070942116241018760475787802387922857544896772768868446929747355593987815724147146465104337495673294741242214500186125344682860579372515503274906458585924578553648018018463959745112464186818799638262966694380215257232462590734323613550524480700208339404877555101687977310150274329030096058407380929321824189309351361148710891964177117077032954562263108383227155947869826370640062451952482739341527043657216237669115268009569538157340143760335996316180288330909776130695860732539854555921601499136181748563148000821128128126763779852216530864684584979947039397968266845024140837354783295565150032352362215248938255302932758569004575137530616410162067074282561294299698329281417289948701876933660085546774244892654619999792468508193654726429083893504899124886909769127132585462637505449642565924666550705594661224311779177632225814566546517606518187792589598756974119225953181420203761271144972535201187780323146280833838468974080333135727516241246553845753152595986000400567147413210578074850207605596431963642984652966934673836823288782183026077216587147109763433366280534361263755932475981143924429660381982779871384538306668268203603593055267793447846189790105372875741158990056086720305639976925793560931879163491767984256407740091879031976224662209123517042159804788130213432291761315097253467333879890471530196044911974714927333988513456365018370158593417173538158025918050016160385010458377339574511509140686507171388970419651370015598344811240131743759981580581247960876)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1307903432148383459146290240014449363482573423689499435186788063528652846542763716776319628953,1047162827177569240103929191898048958867985469665724207418881938054779391225217966744851822234,153391671420324870207565653043910590537244165279772252098508207636731995907462180936613750818745104032,199442039594950504747552676833840280529129533469405226043906362547645543069063849206888099,18912295173486241976907161771439124674040313508,5890273409659585289944227169086730402848097283446520570732651759656687239388115218642935151946448318117295835,10714344916158707364817630943357286850374726809503857528720431414368227970798435071389854806947749,1307903432148279707619339714765293804977383643738263863930898658522720744927989354944302004151,10714344916158707364853817958987370513526960336386106623554508311232698209606990409023383587108806,568963797248522115318118589881899007078569848566355066836144333392606163868315695320527798442553151862730,116206172975353772365929322877779267694283496045138175893617944620677383555880641728256324882575931346,5890273409659585289943230458187292880977026593160638307453748140046404689384056768279396405867382407983904767]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 26268030767404893433618753001099821286646026684267325218150973527401056923852797914755753253619606706881183500600056154933953050699154685736077718164007711828864575923309767383724629856804644567292460281186264821507726763905077917458835537795237718771811679933857849775373527324140731346100528952405362138503044011152321642668131010550873271074275455383641999122201172872443913481053288183312458127271369360174017775241775819158395530905048908158129354933116116366810216993023005171352554382929538993506240770961285158563438761145342931414799443658564545244399732652547934991703592606145651745132350392244872575167076703552698714220886110379388512300661097684515020762513852023735795750250764570937745195784204118853510632152134820317581289147600454379083161160736226975321039455334101591471845582347865557276012423704138471787766358655830024053962107454958692414432505589416187206597258717875592181446078704171193695358119296128128280701809808007237807344881141026754315662859956869195129261494651805722763049147812941488346171044165915502160730945059291824685265859255893069928810605228627222204377978140600061306163272197889151731020487870905058813869671180380468638800124294330342002815158583150980583389450153529411470663967643396005835670138958361425661165084305395251092427531473106662150775714951097239150785136803826742418283759304176612503186952283328905930044765264464496216049211771551288440595687949536364934632927492746702326911990580922206907178029345148364008363417916291841337912114975481592855938514859189423981489251885730618706700679642882422727414221690060482159662629852604600529636701002033528820187192142387606862549436045465252318289423768952941396214166812538307336888253501476582147532248735680406440916106736869389799808473542574813655659768758824738332772719275796194916242524711666876668378567936803711829794080366369736702385162961984581638152361660493991708071509002521830858483868797639685695808748538303937825385329604840373312526147055958431777897222538688245579658107290858470006819944051328068491945798471603981640411754341759536310187962225063828182836960962982687059413946064993726913471038703445494735356455586009610509655615388708436393195244452767107309824589275048285795618951950800206643717035244100375530556871151744508679352160495526008280758824337958336456548685498929234153604227952562491340920494795374992996057443648750961019301332844143833525667990155371535641350612168838519681257857952543702631042372327260884066379586352465639736287021056050643726362471376824450174907053371008288317611441082132525010767455400504416883692672631802209549266057426763319490677726117687844148714137287415463997535386436573195136623444167428834915460412014275968992957530015904167152751814693383896426279961454186005)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [29858886215653606488985167549872153,159656180682163050246501430025060278927903276823518526778496207934560047788732283697084448,135618023157807479528903316880071547622178593021413827467230685891289656495077439313799374694118438945,81324306081364728841240410247355271597010215799483365870507950035891094731159963188442868694165350057951380387878,48253119771932689793716430958027000569703902123112927591556726285878060598557064736273176862938424139221567650043,159656362829625488780455406362910698625513205910122336594957604627409623181324937943169297,324948757233093369324216120234383429258530135926836448060402425801929345130477517614123365096936007270845313838092970223594486099,4842113810970125278199638572552887123969027246473791372334769979461931359817417882044533649315375186688441302137964706209,4842113811270793815316623088821373372603621926372344704577692649530110393719305162106360939760443815995676152228401494442,4842113811270793815316623088829524500812836270580722024873823018448087755159512424930579880721342124191379004023696898497,978689539868496162514619271614151361788053360025654167825432383257296906294155798011513673707959718952407658677642210937337863998624454664108543]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 5741935864816669011567118718734202418113958658326914217257974684416307970712690593035747225861870498793493721820917389617332173511580778224393041135870504608205040702582076907944142686799899897417046463001776018426704696470890823505034587204441383021512902010588898906759928101526019701633419968321636432693962108535887255676799722280191157360338895891412569654194774766297966042263274670700673219691356041860489482663251669043695561610494128354329166195996363778569365414633890546953272593345295363348315096084470563509036288326125607466550823327571461212887059665701264265017580796461192872947541666085073232038823477825895746482014358592184989546688167762448857849255672771203611611946778972908440377647003708016643164602537283439491255429369859985639702575997841207346915760105750256465780393422993010875130165159114291027787252256667406075993732817299617805006591602133111239728746650579310554736004193542451333992388077712261564213862284332960708812238837323642755048421344094914070370331040750131637400967651207168207538399849422580720367439503359551343981153358747647148126593098460941115038665826763940169459984191544725279162494718254686463936250752895356118541540968938265072183193718666195307308345705357917097090751146890933185030810841798681827944114111477901463339069058921424815485643112513999328954895462624919443771813238814800787433047348438752129931256655087365886096465752161377634470384101469073258016739533599494969286284295192578986039535200007371692826208353956662822445202157654658806124484810189433701285219744838558561006934779758198113492613564237386794812138694766755688642372267379458578722329886292981145760437952651346913683339038658884157850380248888501071210654731469716406504834796241436538235776102993249250909522748416119193355991868038864452924378277670964974243854034804315685099102155640968012717753882410258366301126601325172552686997550425000367585403350035882382582675946304099056875303451009663863140190864603140046612560007001550013835416285003173728625003274125565573028871412443868911514978362153270636823225161440988309977261875077895847774642282222765114506391980554002021580761871561150617347382055999408705309401985372358840048349115953202841537112729670885759394269494857184487625640219126135692147141763905232056824200038818317136259447282821120008455149676724268921158777711902509832979981944472514380371296546158430000408086473360129877057942306200266332207032493911175592208117646438389380748230028190071667987008290931290043468276358544272945166571472563008429423742338481122949794265884849276366554490004266209731184458406956160324360102752943781594196887203302614536104333645986503829826541804806281254887768151898394949816599167414657375467565948531650748719435764798818502598449337786004)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [303082807254484882779267789745174100583,895967350459632627597447146555574545804989414964622728745112000718477342725889821930841249309670718421609,281815159004974888111431009471082805978,1034939117892732805100198350627025570536873699487045922036043900435266542543863226738319407836,63885019202873956660026973316201855726529984424385132930954106769597458366849320655143990025603621201662913395424,69453588510943372405807717485253387224241637904368808722399400466097036170641934196036794320894933730,4337685633254643532393705511036638364467662247213457913325720921515623287916664038420242216366924186736565239811816930023,281811183622982011441178789212788636392,30506001937268728167677502061066985,4337865405359073281953751082119877872993078141012515730553345272058612062555919996653062111159211962398126578693300140778,1034939117892732819577080914890752009353878038954563650260458238761836310729139922556202105588,1075146929833856964442953266234539214454162545360573518937928893422084059073458783764752308692975372843765,492563259969021465345438907113744412604006948417469404382972854492770575533359842074808777385586922492906042965474038,1503458885876390371901110500852594108438324609530818219302705706458858503956841021942989437687,63887698015983229109079151016592828000911609850718407937331344360132827209019818028487490421705515840155383085817,8478221253777267139380824888336595120146684314498145595996015912329995975053902387878754057829115,895967350459632627597507854956646906799761192587426262577796114918811136105720009450230785200886781164315,38182514085995975939713776090361655258007893253325716167350032330824221534138473426093749113213514575730863881047,126335341539640235108253392482410941119529777005241041827447370244408785125194626148449113,38944762041267400769707977877273434,895967350459632627597446961288231766166481541838837706176446908762951592102153279898148086932640660306779,8478221253777267139380824888336595120146684248638862376136108754385083137442083790665093885311836,8478221253777267139380824888336595120146684248638862376125217060187621536779509995613156741856093,1034939117892732805100198350627025771502280792070173629899427013633502578746679923576494209886,1047162827177628525653618697790105827212309917874545081651030746023567593508230018267227470687,1034939117892732848524219585007838335876714285040048458162995274126384130789895272604956212064,126335341539640240077510762171616868072553632469290034866516279285878925771457153300806497,1034939118864082119644555492467969036854651874584224966520183695052676559376086182590452710242,126335341658213149370484528642801173611827373638193149942949078824453717615912647179484003,9247955383469784257010539413031944808499657719023990903823137726379353241356341990608038188043832358378519396,1034939117892732805100198350627025570536873699487045894811460623636873677057857225817436830565,1137859782614925121370965467956758823654845613676862487879815670002668611109540645909558077305869605911398,8478221253777267139380824888336595120146684314498145595996015912411125613468509069574543062973287,138898899244981997111905223568430736044482002444020005838759942596002176117243911775762768840804645736,568963797081648106748376821639195637659091495915351291001732665295416812701116312708284075385371786066793,1128900803646213898560856861939662198056936869220304781705710018396415730003784685167128268393571590191978,568963797081648106748376821639195637659091495915351291001732665295416812701116312708284075385371786066795,126335341539640236543816632614848208905958630983453003211548485534641009528244750715566956,126335341539640234997582806473025582340935004732698461039578260314536820053685532574727021,9321351819491236721272348259284823727494382295055862833698076101365049099265312903251371799948947996102736750,1034939117892732805100198350627025771502280792070173629898097055470971931413640854415167568751,8478221253777267139380824888336593473838069346197880282505918872875991036415958788982224717986672,8478221253777267139380824888336595120146684248638862376125217060106491898364903313917367736712049,1034939117892732805100198350627025570536939558770265792834896042809704816936255492335635381106,126335341658213149370484528642801173611827373638193149942949078824453717615912647179484019,12282960395663125706576475008825551684536087919166108948283834678935924895204855879742379811519348,8478221253777267139380824888336593473838412706016786541167716121061061564898557185186558594104181,1034939117892732805100198350627025570536939558770265792840878298957482669824457886207943228278,8478221253777267139380824888336593473838608907360057768782877412111016359792366666106657940028279,8478221253777267139380824888336595120146684248638862376087100117937054846690584501345415801715576,1034939117892732805100198350627025570536915613527439763322813908411020996868255431331162471289,1034939117892732805100198350627025570536939558770265792836889884803382190745611202926055897978,1034939117892732805100198350627025570536939558770265792829578562790339606041906521573995690875,1034939117892732805100198350627025570536915613527439763323478684668190284018070726439312931708,1110982845708791469352306451372337699914404052179530267472273118857169980628169759558394191825727599524733,1110982845708758872300775971906877846483476824029705591482802791355786002765057932088921943155869715905406,126335341598927599680978636585932829287379164817318917794141110036251434603861124803836799,1034939117892732805100198350627025570536939558770265792830908196513545966388302759802020412288,1034939117892732805100198350627025570536873699487045883919101649868576453618368958997379267457,1034939117892732805100198350627025570536915613527439763322813259324386406298923945244357671810,126335341539640234997582806473025582346922046190024504843350618124442219990139748195875715,135618023157807479225346459371362460545776400871829104535228292145151094991915314631573233025547352964,1034939117892732805100198350627025771502280792070173629894773823172705538802140025411692772229,1227449572302012836906930324191110718744719157589366236658372839104863971132003503513845537512998022790022,8478221253777267139380824888336593474240392482227355872141339508661902075294874505024189025598343,1128900803646213896074119085199366573624811014182570523568599883465703548748616665975893816090063368469384,41650803200400475261606667940091980740882109480160407872219167122350272549306053095935553588998978149974258531090378925390729,1137860329527738857576644559167875341844651907778946474643899497264591669408372790617046683064569612581770,1034939117892732805100198350627025771502280795725132001581023899931142871031422227186108709771,9247955383469784314050033488063106164735674966757659581299690929853465949681605935540183555972398586389445516,9247955383469784305901889582725177198519599927274649671313176009145347524035318030619522217144628587779963789,8807608129509460633406830142030192417947589325968028941993736501531716351454412570662894066400346384973806478,1256566253950259105497863057228661226878408523052433280276045908181468670941193907306564863743222888905615,200601448510939502514654155738298906943567186639761,1110983392621605205557985542559934170860723535239153569465640917971469390924339062682650588913785295190931,2308641085631177171886985717294269946149780,303083537510371967587892609253338430358,8478221253777267139380824888336593473838608907360057768782871429935998220354085145408574637325244,24345952098992429396842286361914788346672334949453924414301200549249709585147835300830,8478221253777267272789595283840758860547714192608990152632398332580116184627804675055270737591263,812930679562905320652011979521542531252459654944401091852114344934,38182514108393149888324213107069765607562923062861277205364932112731775511434581454162539858159695428613086231547,4660951425692861424941998333194758173567532146657610730643587827767840354183666408253535728369498572086950911]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 11031587769069387965571294725542783935986186877168781807393055036646560193794980516576942787261921204904095350675049155346383910436856002667768590157093817623267751713401031581970261115416125659215384948546285041723512218078888161598002657803779523707307725536431906107341548247489731403155524877832210013509231963606572197268315249495989153504998384107225184357372530534365019347688934958010119274758620739457539231847820528952750200281960223567693827395083017305833571333492016096138250188925195788722498872945766966393070060439393930051565780438635591209568911054389597976156545914000351117503626210381653123155333462847390195730354386272479115469580576886455341535910468842094610509588457261842499691562889589802945777033265413329350228450000026325256651638605947712998584909795865722961219445600146096901673691029377973065130153031266021464745499115971249505087651180352146098923679587702665750116139401822773077640722584404704865470016583901849246704562866677226817648887680483946046954249799621829537331045244254386948604510176660022157748811398739808964300427912510938665138152204399182407733449509446651122549408621647132675407305177839234024653993482803203508641782949993382399453156183677194915626130219119928211786953442819128889016005066970918782438278058008601365668358294687462106829113799067780439179579479301251236863609845822066506290810845557604866369202252197140995088988036909707621016093087211035935285393304808090811383500394198104883935644821915291849876137752124029057480872114205138842937769509863656514147780348951974404463412734815579968850993377536080322910242221960388741961111335000328943395183333457450622241150200799409890345752044659971098729249270739547818922350828729507452476159266921819677198847370897186768660635603489518256199873927692961923622709784048922423822137435628090313985347342693676305120533837226539289368404831292748291618868771972002337348597305546722708995562027310398371467569175749005279811111540318809107165257639216434854446705747199178207117562664499739487719411489224289867078622575440801417714218802966084971254078079657101499508304609609069903153091694631665913420817631499163438226878212030670348096740842753214920793739475285573600078259706544819671539629548440610483248057937025661736119320727974364926201566270773325922550727282106050161419278675866132102464572585189361229593038873900297588714534967335981409771197817893392761727790061858841046999152339927312330648832781602085383155145706713240430638126755537859908669738596497509289111044411319340057089328748975233903615614164466067362773436924494372637292542621037833756837969777822222423226096314928055713069015029233757406261935467869028341705540369148991200273293580022337434511343818951089889592535107917355259441027352540747349799031166925517783219369214614667449900770068432981689370871042861421371642352858268414618555496327989985260635056989568498953809090729947001511014882986539207195142388746706898277612954843053942454775013110260260018421537702738461750977099086027083007828035980836019348761835680949162270337348541102536377931069676517859137621603160701106336736623121375796037373927384)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2562385145576451853293773735621706309395774117018243140914305495056233103055932635830276699455505594288229328432016768015,126335341539640238641947522039179600286124046669709303626200716035792172271678774361308238,8478221253777267398771388926220961703247806203855565386509584544611241605126546412886612607351888,8478221253777267398771389920139840446279139153102979838788597861075691445238098730983076137122898,69453588510943374530987195241155719216490902346675211198191653829978163917742332443680162201607453779,8478221253777267391362505902057703199320122753180697976812606626411595406823287887279101617224788,69453588510943374470234328196834745064008786414396964283780335952020696032263767773166929294791916629,64636552829364590829517038342467437242770816649502116292156910370695426898611228853756106087238932528640882228310,69453588510943374470234328196834556331215066500196909209000784435487197902032042927080364647162952792,2562385144524213013861899825381856067270075511677896064227854986129539974314873957122479020210136989798930378398246222937,69453588510943374470234328196834556331216070762914785116360332960594253825443778490252001027872111707,38182514090475191950905861949240040510207536651321033619186939699053389644709432130449199525476982823193086639196,69453588510943374530942729269195551102993693566448617800474533294387633655631297879787892243934854237,529502640778130090335859496162749967842704375245422701848335644309490313667831183527882696094403266546225734066748510,69453588510943374530750051231158557907655334099851656559047470801871754853183296200027438343572798674,1034939117892732805100198350627025570536915613527439763321484031328601490426020138184077327627,1034939117892732805100198350627025570536939563886725801853377860069892551005438122106474839313,8478221253777267346920054651592876136714492162378522005738543477711318112636172218948976283598099,1034939119228436288462283984711419547181880383430126566386029303255635518308063808911524871451,7798464258163324787600948891137921841617429739304825797220641498076684817299423602270309832073684476745596302,1731606915225956565090126943226637687900472807097479583587500378405002877914297517851698904482,573444107586085864751475633498211642238781938198168703227641102345745276739135146516019560962190733327779,70000501414317121615603041424246026884582263068580474065699646687279769559830752033233763506260655524,70000501414317122040561861597851265557374012042032542237151115879260765628781633369440873181834493349,8478221260739914251321290069935893879896156449933476830514547734009041554007391715416050118016422,69453588600580915815080210389337966067885551144098161878524779129212522809930649478955163010470100391,8478221260740217808178798779022970282088306034656408832908293872570544716132073941557718689103272,69453588567983864284600744929484535140657401319422172408197277745234659698103180006706493152586481065,70000501414317121494171397985808912387368610767400155246323893428622818979233773735352251068165766570,8478221253777267154218495904828997787088900306506959938958417967407999333074242421225038733753771,7780116269236138469208256655205339115406684160244656378222476066948397674536749811005620736082633539627105709,2562385146628672320091870815422043723784940981013460937704595167152942888708274034259950850633694980395931861895251869119,1034939117892732834958147464544940588874684517676819402026762841710809741344656138022915947969,7890204202803294778993779033779204347266888237307172014182888511282511947246549395084867511575200346293779909,568963797815901824353635386793542242636669466638330069048083203198856484449584945730154312395780543069692,18824057035093008670463248097885695]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1871672404822736600878815508710501483486232117048846090003264401921585114289021137924367153979501115204877320111002538846107358154076896409302966393389590674223643076647772056956337049143533950225176321245084062709496547276682945128863947517084233814589657721821678992639348002034429190036893825501815021178451370962212845238480900318105642011157648853734664269825982036895384659577092252870755158494949732879840970934810232774180870579412275438577413839665803585289685959154934304028494345282356316846778151761011915956828836456398447816491980372984746825299279603808922808038738093397536401869731565470902733090782833615522172393460808357390983065843453164804491672664425053810917199218203096639843253146396132492639601130783633961932119601857073999448468041698484397503420881808373951312905610145401636795983128119198575453862915529197702826808736904130824190329049723210229775835134989970168041192038788698835047538095711558937970113020729306769053177251841249103830640889371132722807136141555934246416012849325621338353058886113821696948483378019537662746479160706724797787064557101279364324535284703833361791970045490652909879015989124955486183841797995880199832070736575787590809774410420870642990853430097129628280180903339999507398350163145059356081051388286046688507824693023750111997885529584453493991592193334384852770163785717297154564023221078678285468953237309233167083046742047985763571541563846767035034337112467520056824986811682496206636672558031229577827913314013756407648588735341436939886221040605406733111618378867545835804476602677162324095339716233014735983849129553182972113649164502166624626961506272390847524815444298573393237709589084466460308554597980449262933727052678116158236934776098987604916009969690006237503884471669231493593978898637252182268794004852735036183303639424864129386346921129274618738963718881736940859691088587372424507069655732517095923840620287208540670702438050925445409551023254122002750447309287268816638518841763861640518484488210133658631195072367743887622089598285659766601145162512510559418790013341639567176851644292813271434365258427265439844441510886889208003633313792889697034852327519378506450317654312632070750140736640989290524766393468729659471703400212591071430592716966394987278685111760448946620656988537340465029672057464284247072506936027026763760137726250669283475453410891263924815917889799038064209364654979331835842919451507838834949176091978292787554739276256986087041754965711001681611482053253628875332628446648553331692429808175648472845014199274762106537789834086733687098225904979431553031986030986689806715601519795073618297004855337001935170542052649022196809403032257632888950229478062677952503848785410952001415136546539918091829100956162318337426097879915333969120136884009811744293421924335035320629018203548046086845923794147523129164689182964697874596923473205969855069695292635839611324145405578968372132792579478424826323189329196895324192951170240475016979284168908494581943436370003534663567489477176816)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1287211731689061390534317797345018406139053604269735538,1034939117892732805101744382283185869208938488637590762930945057712926792143786329320789753635,4337685633254643532393706111746320595324360822534009734722976926822632359408770102311214461948743461592375218656732364605,1034939117892732837668711192044560428023542300699140043697670203156172768675628017885324099391,126335341539640235770821041774305064713265607962434043645962302973823439336385279464423283,69453588510943372405807717485253387224241637904368808722399335129888339629355713093624796404884029300,38182514085995975939713776090361655255293574220870756283011938387636788622774038998641210759970681184979488194424,15421794634203095940931159134348643497401727903684385133559222650572864755047304642460,69453588596499881215306724730360571974600028234410539028245382406430802931295630836328775983055355806,115932766634764350491885199527927167984927515970835563520615480422918785025180438891597062973385981855,949721224271989559229523554535493679124516568349327119671163642153925019133691173277941983040135783104416,8478221253777267398773199613232459733095213085456743828200125546777550940585498199372063110709158,5651749553596617852719293418274352879943056220097287646536163454182261700168468536523857493675188747646386087,5651749553596617852719293418274352879943056220098291982852738900547667944907332696062148281948338179847339944,115932766634753409258956129322042686535731656846560552533963409395057317711279625749369730222465859501,8478221253777267139380824888336595120146684290552902769966502500318514871727392152524602499776430,1034939119228377002912594478819362678837555935221305692153880495286847316025051757389149224879,126335341539640238973231346685127005373967566003312989627186164321110535252302787961274288,1034939118256998090822469112704062770529768787251957174733064126822773087618285467701440790449,126335341702677311638207096131814894409427533206435941034026459675214753602272851006701490,126335341539640239857194107627346988149316113798838298106204922147190798588615732964212659,1034939118257027735412307566886617508339715369847897054069773532668744060584846601905951063988,1034939118257012914024885190413603291253634257795691835511736330676547010014093589025357152181,1034939117892732828622454220379230651884503773157552815208337224699750550339262038776066719670,1034939118135581285061232226171754610043019757352433631325371502608864973592562306949079744440,1034939118014164479296903303356190942874403744891383984729615050048279022167650499740198617017,8478221259745753460567871877911132040570568767761561495650078102633090715782577381666290967625658,8478221253777267154218497450928035711697169762922726759036730766539815432127127771359154731597756,82523053139768464255079728345782195922983619691014255358397477679706722716134450426849814720521414408721511071677,308697109349916255185434722673894585836360669237940054321299955124225055681248504661036824055243836388711043487951310450025676735,949721224271920300006328204237927366665154511223502230499558149857354999312643033731281508815546064420800,124681769533887943694356272820754526885669709180347924430414624388647004427360232258734158964173422530,1021393056021610034744166572157900309956359191292446452399264852996711063425326725384637763556781500514243,1021393056021679293967361907620506612050125571726430966208275549437373296342357321844000475999951655124932,1034939118742665313878901380433928247088516968271894311338814579290383272097903297131775639493,15421794621538114623728369930789255656851436211896833732947769729723395646273186021319,8367251914928996029826776477074574465345914039959409428410925466614177901754948051159984272723773445682347976,1034939117771301218663339986655100990751449440627865868665925314984552887253254271254311485385,126322207577478186577054108210945675203174672382091630737345392901328367832573014810379206141820387275,2562385145275783352007508938533030649776230456991383223186809548372724745500771294858178826307717255325551068459370135501,1128900803646213904529039255703754994403384871794121299740869604180585095136200448777148955251770279444431,1021393056021610034744166594380932425608220208893067695055731679061531244157477557720422886245903305392080,1034939117892732806911437488382443608230433019281001207229692014601494162390216591594146086866,15421794621538115109037029624649250742552774421261456736170521126062846454577762516947,568963797248530267936172252422084097285546487716812838863281185328094127421518841676858932578745244041173,8478221253777267398771389920139840446279310792603556818340733995942732279866664029764760700567510,8807608129509460633406830142030192414192796668853225903452584885456418690886361414451929590982140643812425687,8478221264719350075083030402567224365924166870152551216210559026334608603517588984488199658258392,137805273882594469735610221799103381638459209936476713013374839459865467696591704665525345233148166105,8478221260739914251297769801620839460298706696548494132810077095073232253007768628834086569492442,1021393056021610034744166572157897549015176015334954108422848227746680349527860189334333958434118959218651,4337685633254643532393706445571707299513959466204401793306467671613913220680419975646271873303211974011087468586292330461,8478221256264005123639545099886253339624872495512418455337566054344311411107029849515332514987998,951960969014077732861443704467814603774635257443075338331820137448904376972669331338870402253244160131039,1034939117892732813243817368548172643648900411235069550973707640046850689302562247937148174308,299838398012599802090766309,8478221260739914251295958562483107080530264459400889655215704225212662499087522621887587425566695,38483182627595730816420978168570319205787814870526682518344522051652764279652679813667430617648113200028868263935]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 19281598608034488454374563779758180651931760744833674444260186917342862264051794439837285497304987393477797317753796422582458167794525642759579027651663330057673554359587689713812058752018899618866974788180765418668799758291973288320506213081333498312013795098447675640463234894871485591302119401087929101993322037585258126295632617003869198903717932992514700210933797065486733419120509160166899005392287134489896966021564932574423482665107981338946737290027274111516397140437439763661743720764376729772757700623874051084969041440813242111975460689989101077922984046931064399160861006118253422670060173390359911187999467292720877423767569749881580463425257630740663632151960362725202544497140507549359688393042955094421694490858474628401999540214142885723146017691318421264938152138542335624527644397985551459959554245492538781681040680524418557533371413132208212106100673302790466004085914360279728671335530925553333559899518267625832374613810533118431344376769124047046024632790268735909072656228862584847900577476167494526842023567670051847331080410294469454445534018055772687096429644321138063261021828081097257191381947832291846409235658260827243764173651011821528598032779638533100412397749707889359635742182552644206032470438431915548104419246006968242409409287712986530542598505014008535779761431773356497936625956326339268867061430884490011793874623726915331131281025982511990764433467554095274342965976651647615735010579113931790779597239750755108748837054029587243992106171421557344226664094789217808185495130491169687743315947095961025800524926443213715872933988585338522209653104893020324752185593736945182015017866577143561495623803589121537901298112605849907608842287477378020939285565393741658777466987849237394312057013060500132440227104643993278125498042615825832624637467180598306067116971072179626877066767769942490791111445413791084903636331661235951792885416013915120313519486780946533412518883655835026122630719526968315226127991279135473552905706111786024463814267998113592873507051750448109523519555896206970885669112725012323187122404989224519823038909129755458304045776008037158531773519222619035653771125663627993661991221367598134529428864583766651429300933674789690431046577479326157795908510797679042677439085118965306553312199230655177884572391222757560791496013883094624183548661121039870703056656332308617459945267504404825119821802113876044521129355324579919636717131407017139853330123796333746953428596510552103430261040788831570893015943439525454826187985630188551523072794422156143198312909310503795880266049086354834573076827372660695310075646564728574219186720246867304961599381779654260459046563560564347933637897596469832880653076456146150776048751830944396535226272527983817104677442739665593471803022395542411661486248040630545880244289136184664487855077548118681979272338072408531314067296337985170048360752348752115750860110747061583131049020880099827124822207581939638787722644635804143134982975177224604335714898009745513120841694665742913414205902649817792022461061159666404281734076449266538493298773779666468965647609051674468373871560310398276954491667564997045768)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1882543288761976882779342032567047809674247581801038614426289709065261170066309613]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 494 s24 16384 (Replay.Compact.unpack 494 16384 341835936150501071393046710483871198465296822951586569520584348481081272197108765768850298796670050525849636762101204432413784605978760275953981007547138408936594739913812245209424910354645086298957581312838902433935558580545130094007335476935720736506767396840392215353621421866529848547522388889540331985943576109555432355794200527099968602196364768133178509489260116282808374012494563222910491855049531237417096827905392738211369271645392838474796940885631389749402686275954780400088528404822891764557309837193226360218045888025158936301721505312425024010646835398766206293070881431163212614496390208129624502399686442979494388411232080315355314890712128467069022946147605753917521131063091885898576039598465222980224684142556383139580437792397395614375625798074075316972190485561374646564859946242438177365338317064865061145186339429304544313753054233332524038546252848027713032346614448839470320409431379049321974185100909969489123679415050173680190350750831089036550932999863199126806416216638733991634312855049092057393152684314073829370962920825510425967073734278990870159058053613209694691505303632807992498272483891460080511454885531502392840592790764615530812579220803277492526812231947147591562769667242452418578834731600063927490534849635595632379368741964067759697822903481787955851752572689965534462896922022433822116267450488723227315458114397742337514152864907064436118415886716821411792270276426745731921870844855188610207676228593620397386084710060567506806081760007941304332637800761488528636192031534781398879552313236716226342618529109504989212650268135134095760820655338323379229954942979599700373104924450904681881783155873260721349819621597150114128925704897969766643610255931807988590176978633988437962468692228660146176075000060902512614482827516545685471252728585062237807379071810476220710179157986804090441194765294966144514163738934073746462147723339824525827137176258693242699546696611028972074874549977828610889807002811098876103366293102152571008471224537909556223065375420827299982593851208166215492877781205958018131992278331787099597963834518821590549544204964595575042591897345462441780437734045444947407527235847868239778333907541015892727369975673731968069091289732693213420402406154061199982883992207140444779283136134869226421219341306263520658060281350865940963507853639876040011662484744038375632169166789132770185079961581840897140492201055507604860457726475429070398084499556594478623503518118104055208275694644979082805705098996969865567335503185203776435025618157883592022133157965790986510815630397721178188071489347808230959890935871413443842138329350093062637829193200494854617296258956358989784222184343561406039893894949365592630541238674337178938208595952110083644960691061152701568193928830195400604)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634385749453036418888525644347315182339489138487276842844168 := by
  have h := step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))))))))) 16877
  rw [show get s25 16877 = 32566525367594646634385749453036418888525644347315182339489138487276842844168 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634385749453036418888525644347315182339489138487276842844168)
    (b1 : f 1 = true)
    (b8 : f 8 = false)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b16 : f 16 = false)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = true)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b86 : f 86 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634385749453036418888525644347315182339489138487276842844168 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634385749453036418888525644347315182339489138487276842844168 : Nat).testBit z.val → z.val=3 ∨ z.val=16 ∨ z.val=18 ∨ z.val=27 ∨ z.val=32 ∨ z.val=40 ∨ z.val=45 ∨ z.val=65 ∨ z.val=72 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b8,b9,b13,b16,b20,b22,b32,b36,b49,b61,b63,b65,b76,b77,b86,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have b8 : total t p u 8 = false := by
    have eq : total t p u 8 = true ↔ (∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 7 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 7 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j8.mp (eq.mp z))
  have b9 : total t p u 9 = false := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j3.mp (eq.mp z))
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b16 : total t p u 16 = false := by
    have eq : total t p u 16 = true ↔ (∃ i, q i = (fun h : Fin 6 => (15 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 15 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 15 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j9.mp (eq.mp z))
  have b20 : total t p u 20 = false := by
    have eq : total t p u 20 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = true := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b36 : total t p u 36 = false := by
    have eq : total t p u 36 = true ↔ (∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 35 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 35 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j6.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b61 : total t p u 61 = true := by
    exact unit27 (f:=total t p u) (x:=slot 60 0) (portPin (p:=p) (d:=u) (t:=t) hp 60 0 (incl (by decide)) (by decide))
  have b63 : total t p u 63 = true := by
    have eq : total t p u 63 = true ↔ (∃ i, q i = (fun h : Fin 6 => (62 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 62 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 62 (by decide)]
    exact eq.mpr (j2.mpr trivial)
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
  have b112 : total t p u 112 = true := by
    have eq : total t p u 112 = true ↔ (∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 47 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 47 (by decide)]
    exact eq.mpr (j5.mpr trivial)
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
  exact block27 (total t p u) result b1 b8 b9 b13 b16 b20 b22 b32 b36 b49 b61 b63 b65 b76 b77 b86 b112 b113 b125 b127
