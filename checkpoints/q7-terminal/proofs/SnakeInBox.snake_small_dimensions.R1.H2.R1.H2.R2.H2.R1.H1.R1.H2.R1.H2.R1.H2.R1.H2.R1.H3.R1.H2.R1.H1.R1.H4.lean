import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (leaf 37934560485379))) (.fork (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 8246941245443) (leaf 39033266823171)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 33, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 33, 65] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39035280089091) (leaf 13745036271623))) (.fork (.fork (leaf 13745036271621) (leaf 653673446877058986333161201668)) (.fork (leaf 653673446877058986333161201670) (.fork (leaf 18143619719177) (leaf 4342025))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 25839664226311)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12, 20, 36, 68] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12, 20, 36, 68] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 44535522664463) (.fork (leaf 44532435656719) (leaf 79720028971023))))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4342033) (leaf 4374801)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [3, 15, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 4342037) (leaf 84116464934933)) (.fork (leaf 84116465000473) (.fork (leaf 84118612484121) (leaf 84118612418569))))) (.fork (.fork (.fork (leaf 66526426636313) (leaf 85214231765019)) (.fork (leaf 85216110813211) (.fork (leaf 85218258296859) (leaf 85216110829595)))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [2, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 44, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 44, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 28, 44, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 45, 77] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 51129237069845)) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))) (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 52229017165851) (.fork (leaf 18144022437905) (leaf 18143888220177))))) (.fork (.fork (.fork (leaf 713101823203226734181090525200) (leaf 713101823203226734181224742928)) (.fork (leaf 713101823203226734181224775704) (leaf 4342049))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (.fork (leaf 95111044505643) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95115071037477) (leaf 95111849811981)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))) (.fork (.fork (leaf 4358445) (leaf 4374829)) (.fork (leaf 61026049810447) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695672337)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4210995)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 66528305684533) (leaf 4243765)) (.fork (leaf 66524279136309) (.fork (leaf 66524279136281) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 772530197463219540782976663576) (leaf 4374841)) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 68723570860077)))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 69823216672815) (.fork (leaf 69823216607263) (leaf 4399639)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 12, 92] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 802244386511814691661852196868) (leaf 802244386511814693861076803650))))) (.fork (.fork (.fork (leaf 51132995575877) (leaf 4342085)) (.fork (leaf 4391237) (leaf 807196751205662003570263212038))) (.fork (.fork (leaf 4211015) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [41, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 2] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 43, 51, 3, 99] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4342091) (leaf 4391243))) (.fork (.fork (leaf 51132458688581) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (leaf 4342093))) (.fork (.fork (leaf 4391245) (leaf 52232104534087)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)) (.fork (leaf 62129856716879) (leaf 4211023))) (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418129) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 841863304062557166928214507588)) (.fork (leaf 66528305946709) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 66526426882133) (leaf 66526426882073)) (.fork (leaf 66526426865689) (.fork (leaf 51133398212635) (leaf 67626206978075)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [44, 46, 34, 58, 10, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626072629275)) (.fork (leaf 68725718605901) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 69825364451415) (.fork (leaf 69825364451407) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 4366867) (.fork (leaf 124801751228515) (leaf 124801348558915)))) (.fork (.fork (leaf 124801751244899) (leaf 124801482776643)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 62, 14] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 63, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 33, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 33, 113] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 57731139264581) (leaf 55531981545509))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4243813)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4276583)) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 891386950410702958152473182248) (leaf 70926621089897)) (.fork (leaf 4358505) (.fork (leaf 61030076801099) (leaf 67627146567755)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 19] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 51 [52, 55, 59, 35, 19, 115] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 50 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 59930564993069)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 69826438324271) (leaf 69826438094895)))) (.fork (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (leaf 4260209))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 70927023808631))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 69827377979507)))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997233119323)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4325757)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023808625) (leaf 70926889590897))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 29, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 90719709601923) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (leaf 78624276406403))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 74, 82] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4473223) (leaf 4571527)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [76, 84, 100] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998)) (.fork (leaf 114912857825423) (leaf 131405532487823))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 88520417992841) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392))))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (.fork (leaf 4424081) (leaf 4456849)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 1000319631452557347465475424276)))) (.fork (.fork (leaf 101716973527189) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [74, 77, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 73 [75, 77, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 89] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 73 [77, 65, 105] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [78, 66, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))))) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1010224360840251973481320841352) (leaf 4424089))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 1015176725534081272640691126410)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 107, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 12] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 92, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 123705863954585))))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 123705863938201) (.fork (leaf 123705863938193) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 141302345244833)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 125905692565637) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (.fork (leaf 101717107876007) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 66, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 105015105872015)) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 105015642841255) (.fork (leaf 100617327796375) (leaf 105015642742935)))) (.fork (.fork (leaf 135802505322663) (leaf 105015642742839)) (.fork (leaf 135801968320663) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 95, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [83, 75, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 106115691389111)) (.fork (leaf 136905775063223) (leaf 4407735))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 106115288604825)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (leaf 138001528610971))) (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 103915996946589))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [84, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 117111478853765) (.fork (leaf 125908377182341) (leaf 1119166712108040132263515553860)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [106, 114, 66] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912724066501) (leaf 119311307448517)) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 114912858284231) (leaf 122609976598727))))) (.fork (.fork (.fork (leaf 4587975) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 119311039013061) (leaf 128107132035269)))) (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 128107668906121) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4587979) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981))))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 122609439694991)) (.fork (leaf 122609439662223) (leaf 131405532684431))) (.fork (.fork (leaf 131406606491791) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 123710025113807) (leaf 132507191877839))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 123709085573325) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 114912858284177)) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 141303419248849)) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4407763) (leaf 1158785629363652716748094996564))))) (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 123709890961621) (leaf 136905641107669)))) (.fork (.fork (leaf 4473301) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [104, 112, 120, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 0 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)) (.fork (leaf 123710025179351) (leaf 4407767))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 122610379350171)) (.fork (leaf 122610245001371) (leaf 138003676356763))) (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 123709890977997) (.fork (leaf 139103322218715) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (leaf 141304224555229)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 123710025162959)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4489695) (leaf 141302345490653))) (.fork (.fork (leaf 141302345490649) (leaf 123710025179297)) (.fork (leaf 123710025113761) (.fork (leaf 141302345474265) (leaf 123709622460577))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4489697) (leaf 4522465)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 104, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 104, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (leaf 129208120270947))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 135805726941411) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 132506789388457)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 83] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 124, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 4473321) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 130307900154029) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127393965) (.fork (leaf 132507192090799) (leaf 132507192058031)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742))) (.fork (.fork (leaf 4456943) (leaf 4588015)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716307)) (.fork (leaf 136905641320661) (.fork (leaf 139104664576181) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 136905641205973)) (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983342708))) (.fork (.fork (leaf 141304224751861) (leaf 4473333)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440055) (leaf 136905775308983)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [122, 124, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4588025)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307)))) (.fork (.fork (leaf 139105067163867) (leaf 139105067163835)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4440573) (leaf 4465183))) (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 1267728283084220674327277207680) (leaf 4489729)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522497) (leaf 4588033)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1450033)))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1597507) (leaf 1613893)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 9 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 15 (by decide)),(Wedge.Fifth.gone h fit 17 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 18 (by decide)),⟨(Wedge.Fifth.gone h fit 20 (by decide)),(Wedge.Fifth.gone h fit 23 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 29 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 30 (by decide)),⟨(Wedge.Fifth.gone h fit 32 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1892455) (leaf 1908841))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 34 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 43 (by decide)),⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 47 (by decide)),(Wedge.Fifth.gone h fit 49 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 50 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (leaf 84122370514961))) (.fork (.fork (leaf 100615045177361) (leaf 137998441078801)) (.fork (leaf 137998977949721) (.fork (leaf 9664815120) (leaf 12885426187))))) (.fork (.fork (.fork (leaf 12886040640) (leaf 548875)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 16107266160) (.fork (leaf 16644137080) (leaf 16912449547)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),(uniqueC h sub rfl (by decide) 7 11 (by decide))⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 7 26 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 32 0 (by decide))⟩,⟨(jointC h 4 1 32 0 (by decide)),⟨(jointC h 4 0 35 0 (by decide)),(jointC h 4 1 35 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 0 38 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 1 55 0 (by decide)),⟨(jointC h 4 1 59 0 (by decide)),(jointC h 4 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 13825630286)))))) :=
  ⟨⟨⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 1 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),(jointC h 7 0 22 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 31 0 (by decide))⟩,⟨(jointC h 7 0 37 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 42 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 55 0 (by decide)),(jointC h 7 0 59 0 (by decide))⟩,⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 1 22 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 25 0 (by decide)),(jointC h 8 1 31 0 (by decide))⟩,⟨(jointC h 8 1 35 0 (by decide)),⟨(jointC h 8 1 37 0 (by decide)),(jointC h 8 1 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16644202616))) (.fork (.fork (leaf 16912638076) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 548899) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 11677491246)))))) :=
  ⟨⟨⟨⟨(jointC h 8 1 41 0 (by decide)),(jointC h 8 1 42 0 (by decide))⟩,⟨(jointC h 8 1 55 0 (by decide)),(jointC h 8 1 59 0 (by decide))⟩⟩,⟨⟨(jointC h 8 1 61 0 (by decide)),(jointC h 16 0 31 0 (by decide))⟩,⟨(jointC h 16 1 31 0 (by decide)),⟨(jointC h 16 0 32 0 (by decide)),(jointC h 16 1 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 35 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩,⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 61 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩,⟨(jointC h 22 0 25 0 (by decide)),⟨(jointC h 22 0 31 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (.fork (leaf 113261777895476) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 12885450816)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩,⟨(jointC h 22 0 37 0 (by decide)),(jointC h 22 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 41 0 (by decide)),(jointC h 22 0 42 0 (by decide))⟩,⟨(jointC h 22 0 55 0 (by decide)),⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 0 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 37 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩,⟨(jointC h 25 0 59 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 112163071557696) (leaf 113262583201856))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16643981379) (leaf 16912449603)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 35 0 (by decide))⟩,⟨(jointC h 31 0 37 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 41 0 (by decide)),(jointC h 31 0 42 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 0 35 0 (by decide)),(jointC h 32 1 35 0 (by decide))⟩,⟨(jointC h 32 0 38 0 (by decide)),⟨(jointC h 32 1 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 0 42 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩,⟨(jointC h 32 1 55 0 (by decide)),⟨(jointC h 32 0 59 0 (by decide)),(jointC h 32 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 16913031292) (leaf 112163608428616)) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (leaf 136353133035596))) (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646)))))) :=
  ⟨⟨⟨⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 37 0 (by decide))⟩,⟨(jointC h 35 0 38 0 (by decide)),(jointC h 35 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 42 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 37 0 41 0 (by decide)),(jointC h 37 0 42 0 (by decide))⟩,⟨(jointC h 37 0 55 0 (by decide)),(jointC h 37 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 37 0 61 0 (by decide)),(jointC h 38 0 41 0 (by decide))⟩,⟨(jointC h 38 0 55 0 (by decide)),⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 131955757547606))) (.fork (.fork (leaf 138552827412566) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2727947))))) (.fork (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3121291) (.fork (leaf 3285131) (leaf 3350667)))) (.fork (.fork (leaf 3481739) (leaf 3678347)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3940491)))))) :=
  ⟨⟨⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩,⟨(jointC h 55 0 61 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 0 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 55 0 (by decide)),(endpointC h 4 1 55 0 (by decide))⟩,⟨(endpointC h 4 1 61 0 (by decide)),⟨(endpointC h 4 1 7 1 (by decide)),(endpointC h 4 1 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 0 37 1 (by decide)),⟨(endpointC h 4 1 37 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 20737818640) (leaf 22885302288))) (.fork (.fork (leaf 24764350480) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 27448705040) (leaf 28522446864))))) (.fork (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 30938365968) (leaf 31072583696))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 2482323) (.fork (leaf 2531475) (leaf 2744467)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩,⟨(endpointC h 7 0 25 0 (by decide)),(endpointC h 7 0 41 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 55 0 (by decide)),(endpointC h 7 0 59 0 (by decide))⟩,⟨(endpointC h 7 0 61 0 (by decide)),⟨(endpointC h 7 0 11 1 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩,⟨(endpointC h 7 0 37 1 (by decide)),(endpointC h 7 0 38 1 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 47 1 (by decide)),(endpointC h 7 0 55 1 (by decide))⟩,⟨(endpointC h 8 1 22 0 (by decide)),⟨(endpointC h 8 1 25 0 (by decide)),(endpointC h 8 1 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3022995) (leaf 3088531)) (.fork (leaf 3121299) (leaf 3285139))) (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355))))) (.fork (.fork (.fork (leaf 3743891) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071571)))) (.fork (.fork (leaf 4137107) (leaf 4169875)) (.fork (leaf 2465827) (.fork (leaf 2727971) (leaf 3022883)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 1 55 0 (by decide)),(endpointC h 8 1 59 0 (by decide))⟩,⟨(endpointC h 8 1 61 0 (by decide)),(endpointC h 8 1 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 8 1 11 1 (by decide)),(endpointC h 8 1 19 1 (by decide))⟩,⟨(endpointC h 8 1 25 1 (by decide)),⟨(endpointC h 8 1 26 1 (by decide)),(endpointC h 8 1 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 1 35 1 (by decide)),(endpointC h 8 1 41 1 (by decide))⟩,⟨(endpointC h 8 1 42 1 (by decide)),⟨(endpointC h 8 1 47 1 (by decide)),(endpointC h 8 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 1 59 1 (by decide)),(endpointC h 8 1 61 1 (by decide))⟩,⟨(endpointC h 16 0 21 0 (by decide)),⟨(endpointC h 16 0 37 0 (by decide)),(endpointC h 16 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3023011) (leaf 3285155)) (.fork (leaf 3350691) (leaf 3481763))) (.fork (.fork (leaf 3514531) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940515))))) (.fork (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 24764596270) (leaf 25301467182))) (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 30133305390)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 31 1 (by decide))⟩,⟨(endpointC h 16 0 37 1 (by decide)),⟨(endpointC h 16 1 37 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 55 1 (by decide)),(endpointC h 16 1 59 1 (by decide))⟩,⟨(endpointC h 22 0 55 0 (by decide)),(endpointC h 22 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 61 0 (by decide)),(endpointC h 22 0 7 1 (by decide))⟩,⟨(endpointC h 22 0 11 1 (by decide)),⟨(endpointC h 22 0 19 1 (by decide)),(endpointC h 22 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 32280789038)) (.fork (leaf 33354530862) (leaf 33891401774))) (.fork (.fork (leaf 24764645428) (leaf 26912129076)) (.fork (leaf 28522741812) (.fork (leaf 30133354548) (leaf 30938660916))))) (.fork (.fork (.fork (leaf 32280838196) (leaf 33891450932)) (.fork (leaf 18322292800) (leaf 20335558720))) (.fork (.fork (leaf 22348824640) (leaf 22483042368)) (.fork (leaf 24764743744) (.fork (leaf 25301614656) (leaf 25570050112)))))) :=
  ⟨⟨⟨⟨(endpointC h 22 0 37 1 (by decide)),(endpointC h 22 0 47 1 (by decide))⟩,⟨(endpointC h 22 0 55 1 (by decide)),(endpointC h 22 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),⟨(endpointC h 25 0 31 1 (by decide)),(endpointC h 25 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 22 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 37 0 (by decide)),(endpointC h 31 0 38 0 (by decide))⟩,⟨(endpointC h 31 0 55 0 (by decide)),⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 27717533760) (leaf 28522840128))) (.fork (.fork (leaf 28925493312) (leaf 30133452864)) (.fork (leaf 30670323776) (.fork (leaf 30938759232) (leaf 31475630144))))) (.fork (.fork (.fork (leaf 31609847872) (leaf 32280936512)) (.fork (leaf 33354678336) (leaf 33891549248))) (.fork (.fork (leaf 2728003) (leaf 2793539)) (.fork (leaf 2809923) (.fork (leaf 3022915) (leaf 3023043)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 7 1 (by decide)),(endpointC h 31 0 11 1 (by decide))⟩,⟨(endpointC h 31 0 13 1 (by decide)),(endpointC h 31 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 31 1 (by decide))⟩,⟨(endpointC h 31 0 35 1 (by decide)),⟨(endpointC h 31 0 37 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩,⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 37 0 (by decide)),(endpointC h 32 0 41 0 (by decide))⟩,⟨(endpointC h 32 0 42 0 (by decide)),⟨(endpointC h 32 0 55 0 (by decide)),(endpointC h 32 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121219) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350595))) (.fork (.fork (leaf 3350723) (leaf 3481795)) (.fork (leaf 3579971) (.fork (leaf 3678403) (leaf 3743811))))) (.fork (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 3940419) (leaf 3940547)))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137027) (.fork (leaf 4137155) (leaf 17517051976)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 61 0 (by decide)),(endpointC h 32 0 7 1 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),(endpointC h 32 0 11 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 11 1 (by decide)),(endpointC h 32 1 19 1 (by decide))⟩,⟨(endpointC h 32 0 25 1 (by decide)),⟨(endpointC h 32 1 31 1 (by decide)),(endpointC h 32 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 0 37 1 (by decide))⟩,⟨(endpointC h 32 1 37 1 (by decide)),⟨(endpointC h 32 0 47 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 0 55 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 0 59 1 (by decide)),⟨(endpointC h 32 1 59 1 (by decide)),(endpointC h 35 0 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20335624264) (leaf 24764809288)) (.fork (leaf 25570115656) (leaf 25704333384))) (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 28925558856) (.fork (leaf 30133518408) (leaf 30938824776))))) (.fork (.fork (.fork (leaf 32281002056) (leaf 33354743880)) (.fork (leaf 33891614792) (leaf 18322391116))) (.fork (.fork (leaf 20738310220) (leaf 24764842060)) (.fork (leaf 25301712972) (.fork (leaf 26912325708) (leaf 27449196620)))))) :=
  ⟨⟨⟨⟨(endpointC h 35 0 22 0 (by decide)),(endpointC h 35 0 55 0 (by decide))⟩,⟨(endpointC h 35 0 61 0 (by decide)),(endpointC h 35 0 62 0 (by decide))⟩⟩,⟨⟨(endpointC h 35 0 7 1 (by decide)),(endpointC h 35 0 19 1 (by decide))⟩,⟨(endpointC h 35 0 22 1 (by decide)),⟨(endpointC h 35 0 31 1 (by decide)),(endpointC h 35 0 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩,⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 37 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 37 0 25 0 (by decide)),(endpointC h 37 0 55 0 (by decide))⟩,⟨(endpointC h 37 0 59 0 (by decide)),⟨(endpointC h 37 0 7 1 (by decide)),(endpointC h 37 0 11 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522938444) (leaf 30133551180)) (.fork (leaf 30670422092) (leaf 33891647564))) (.fork (.fork (leaf 20335673422) (leaf 24764858446)) (.fork (leaf 25570164814) (.fork (leaf 26912342094) (leaf 28522954830))))) (.fork (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 32281051214) (.fork (leaf 24764907604) (leaf 28523003988)))) (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 32281100372) (.fork (leaf 24764923990) (leaf 30133633110)))))) :=
  ⟨⟨⟨⟨(endpointC h 37 0 19 1 (by decide)),(endpointC h 37 0 31 1 (by decide))⟩,⟨(endpointC h 37 0 35 1 (by decide)),(endpointC h 37 0 59 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 22 0 (by decide)),(endpointC h 38 0 55 0 (by decide))⟩,⟨(endpointC h 38 0 61 0 (by decide)),⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 31 1 (by decide)),(endpointC h 38 0 37 1 (by decide))⟩,⟨(endpointC h 38 0 47 1 (by decide)),⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 31 1 (by decide)),(endpointC h 41 0 37 1 (by decide))⟩,⟨(endpointC h 41 0 47 1 (by decide)),⟨(endpointC h 42 0 55 0 (by decide)),(endpointC h 42 0 31 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30938939478) (leaf 20335951984)) (.fork (leaf 25302007920) (leaf 26912620656))) (.fork (.fork (leaf 28523233392) (leaf 30133846128)) (.fork (leaf 30939152496) (.fork (leaf 32281329776) (leaf 22483501176))))) (.fork (.fork (.fork (leaf 24765202552) (leaf 25570508920)) (.fork (leaf 26912686200) (leaf 28523298936))) (.fork (.fork (leaf 30133911672) (leaf 30670782584)) (.fork (leaf 30939218040) (.fork (leaf 32281395320) (leaf 18322784380)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 37 1 (by decide)),(endpointC h 55 0 22 0 (by decide))⟩,⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 31 1 (by decide))⟩,⟨(endpointC h 55 0 37 1 (by decide)),⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 59 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 61 0 (by decide))⟩,⟨(endpointC h 59 0 7 1 (by decide)),(endpointC h 59 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 35 1 (by decide))⟩,⟨(endpointC h 59 0 37 1 (by decide)),⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 61 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 22349316220) (leaf 22483533948))) (.fork (.fork (leaf 22886187132) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 26912718972))))) (.fork (.fork (.fork (leaf 27449589884) (leaf 28523331708)) (.fork (leaf 28925984892) (.fork (leaf 30133944444) (leaf 30670815356)))) (.fork (.fork (leaf 30939250812) (leaf 31073468540)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828)))))) :=
  ⟨⟨⟨⟨(endpointC h 61 0 22 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩,⟨(endpointC h 61 0 37 0 (by decide)),(endpointC h 61 0 38 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 41 0 (by decide)),(endpointC h 61 0 55 0 (by decide))⟩,⟨(endpointC h 61 0 59 0 (by decide)),⟨(endpointC h 61 0 62 0 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 19 1 (by decide))⟩,⟨(endpointC h 61 0 22 1 (by decide)),⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 37 1 (by decide)),(endpointC h 61 0 38 1 (by decide))⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72022507954179)) (.fork (leaf 72022507970563) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 4210947) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37933755179011) (leaf 37934560485379))) (.fork (.fork (leaf 37935634227203) (leaf 643768717489364360317315907589)) (.fork (leaf 4243717) (.fork (leaf 8246941245443) (leaf 39033266823171)))))) (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 39035280089091) (leaf 13745036271623))) (.fork (.fork (leaf 13745036271621) (leaf 653673446877058986333161201668)) (.fork (leaf 653673446877058986333161201670) (.fork (leaf 18143619719177) (leaf 4342025))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (leaf 41233498071043))) (.fork (.fork (leaf 24740152582149) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 25839664226311))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43431850270727) (leaf 25840603766799)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 44535522664463) (.fork (leaf 44532435656719) (leaf 79720028971023))))) (.fork (.fork (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (.fork (leaf 673482905652376172523805573128) (leaf 673482904471784551806394269704)) (.fork (leaf 673463561658670717739598970888) (.fork (leaf 4342033) (leaf 4374801)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 683387635040034771392100712452))) (.fork (.fork (leaf 4342037) (leaf 84116464934933)) (.fork (leaf 84116465000473) (.fork (leaf 84118612484121) (leaf 84118612418569))))) (.fork (.fork (.fork (leaf 66526426636313) (leaf 85214231765019)) (.fork (leaf 85216110813211) (.fork (leaf 85218258296859) (leaf 85216110829595)))) (.fork (.fork (leaf 85218258313243) (leaf 698225385127853240133640929290)) (.fork (leaf 4210971) (.fork (leaf 4292891) (leaf 4325659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 51129237069845)) (.fork (leaf 703197093815532109814848192524) (leaf 4243741))) (.fork (.fork (leaf 18144022454287) (leaf 34636831121435)) (.fork (leaf 52229017165851) (.fork (leaf 18144022437905) (leaf 18143888220177))))) (.fork (.fork (.fork (leaf 713101823203226734181090525200) (leaf 713101823203226734181224742928)) (.fork (leaf 713101823203226734181224775704) (leaf 4342049))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 29140078338053)))))) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 727958917284696616160911966214)) (.fork (leaf 4210983) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 737863646672391243276268879882)) (.fork (leaf 4210987) (.fork (leaf 95111044505643) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111849844781))) (.fork (.fork (leaf 95111044505613) (leaf 95115071070253)) (.fork (leaf 95111849812005) (.fork (leaf 95115071037477) (leaf 95111849811981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95115071168557) (leaf 95115071037453)) (.fork (leaf 742796666782183246296282071052) (leaf 4243757))) (.fork (.fork (leaf 4358445) (leaf 4374829)) (.fork (leaf 61026049810447) (.fork (leaf 747768376060085867642511212558) (leaf 747768376060085868192602570766))))) (.fork (.fork (.fork (leaf 747768376060085868192602603534) (leaf 747768376060022817247728025614)) (.fork (leaf 747768376060085868192602603558) (leaf 747768374289135386171611070478))) (.fork (.fork (leaf 69826437963823) (leaf 4210991)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 62125695672337)))))) (.fork (.fork (.fork (.fork (leaf 757673105447744466510940487698) (leaf 4210995)) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))) (.fork (.fork (leaf 66528305684533) (leaf 4243765)) (.fork (leaf 66524279136309) (.fork (leaf 66524279136281) (leaf 66524279119897))))) (.fork (.fork (.fork (leaf 772530197463219540782976663576) (leaf 4374841)) (.fork (leaf 67624193450011) (.fork (leaf 67623924883483) (leaf 68723570860077)))) (.fork (.fork (leaf 68723570810925) (leaf 68723570745373)) (.fork (leaf 69823216672815) (.fork (leaf 69823216607263) (leaf 4399639))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 802244386511814691661852196868) (leaf 802244386511814693861076803650))))) (.fork (.fork (.fork (leaf 51132995575877) (leaf 4342085)) (.fork (leaf 4391237) (leaf 807196751205662003570263212038))) (.fork (.fork (leaf 4211015) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 817101480593356629586108497930) (leaf 44535523156043)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4342091) (leaf 4391243))) (.fork (.fork (leaf 51132458688581) (leaf 822053845287203943693542785036)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 822053845287149898848545570828))))) (.fork (.fork (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)) (.fork (leaf 4227405) (leaf 4342093))) (.fork (.fork (leaf 4391245) (leaf 52232104534087)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 827006209981051255601953849358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 827006209980988204657079271438) (leaf 827006209981051255601953849414)) (.fork (leaf 62129856716879) (leaf 4211023))) (.fork (.fork (leaf 62127843434573) (leaf 44535523155985)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418129) (leaf 841863304062557166928214392852))))) (.fork (.fork (.fork (leaf 841863304062557165278745624596) (leaf 841863304062557166928214507588)) (.fork (leaf 66528305946709) (leaf 846815668756404478836625522758))) (.fork (.fork (leaf 66526426882133) (leaf 66526426882073)) (.fork (leaf 66526426865689) (.fork (leaf 51133398212635) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 52232909840411) (leaf 67626072629275)) (.fork (leaf 68725718605901) (leaf 68725718556749))) (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 69825364451415) (.fork (leaf 69825364451407) (leaf 69825364418639))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 69825364353055)) (.fork (leaf 4366867) (.fork (leaf 124801751228515) (leaf 124801348558915)))) (.fork (.fork (leaf 124801751244899) (leaf 124801482776643)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 57731139264581) (leaf 55531981545509))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4243813)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 886434585716887172541300916262) (leaf 4276583)) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (.fork (leaf 891386950410702958152473182248) (leaf 70926621089897)) (.fork (leaf 4358505) (.fork (leaf 61030076801099) (leaf 67627146567755)))))) (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 59930564993069)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 69826438324271) (leaf 69826438094895)))) (.fork (.fork (leaf 70927023743087) (leaf 911196409186092209084383756336)) (.fork (leaf 911196409186092210183895384112) (.fork (leaf 911196409186092210184163819568) (leaf 911196408632676376074215096368))))))) (.fork (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016176) (leaf 911196409186092210184164016208)) (.fork (leaf 4227441) (leaf 4260209))) (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4334095) (.fork (leaf 4358513) (leaf 4391281))))) (.fork (.fork (.fork (leaf 67627683438643) (leaf 68727597867123)) (.fork (leaf 68727597867109) (leaf 68727597867093))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 70927023808631))) (.fork (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664)) (.fork (leaf 931005867408065628105368862776) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762104))))) (.fork (.fork (.fork (leaf 931005867666333557036501762136) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 69827377979507)))) (.fork (.fork (leaf 69827377979499) (leaf 69827377979483)) (.fork (leaf 69827377979451) (.fork (leaf 137997233135739) (leaf 137997233119323)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137997233119291) (leaf 70927023841403)) (.fork (leaf 940910596906454227163330347068) (leaf 4243837))) (.fork (.fork (leaf 4268551) (leaf 4325757)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779))))) (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023808625) (leaf 70926889590897))) (.fork (.fork (leaf 74225961426947) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (leaf 4538755))) (.fork (.fork (leaf 4563499) (leaf 4571523)) (.fork (leaf 90719709601923) (.fork (leaf 960700713901814876047806603268) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4538757) (leaf 78624276406403))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 965653078595662189055595044870))) (.fork (.fork (leaf 4473223) (leaf 4571527)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941)))))) (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 128106594902153) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 985462537371051437238592258062) (leaf 985452865374135659451705769998)) (.fork (leaf 114912857825423) (leaf 131405532487823))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 88520417992841) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392))))) (.fork (.fork (.fork (leaf 990414902064898750246649135120) (leaf 990414902064898750246649167888)) (.fork (leaf 990414902064831194602836918288) (leaf 990414901474535384244131266576))) (.fork (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)) (.fork (leaf 123709085196433) (.fork (leaf 4424081) (leaf 4456849)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4538769) (leaf 4571537))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 99516339658901))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 1000319631452557347465475424276)))) (.fork (.fork (leaf 101716973527189) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (.fork (leaf 101717107744919) (leaf 119311441272983)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072))))) (.fork (.fork (.fork (leaf 1010224359954776731096469012504) (leaf 1010214688548219814063071363096)) (.fork (leaf 1010224360840251973481320841352) (leaf 4424089))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 1015176725534081272640691126410)))))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4489627)) (.fork (leaf 4522395) (leaf 1020129090227928585098253926428))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 123705863954585))))) (.fork (.fork (.fork (leaf 123705863954577) (leaf 123708011454623)) (.fork (leaf 123705863938201) (.fork (leaf 123705863938193) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (leaf 123705863905425)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 141302345244833))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517413499013) (.fork (leaf 125905692565637) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (.fork (leaf 101717107876007) (leaf 1049843277800734667185862017064)) (.fork (leaf 1049843277800734667185996234792) (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)))))) (.fork (.fork (.fork (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960)) (.fork (leaf 136904835539113) (leaf 4424105))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4571561))))) (.fork (.fork (.fork (leaf 97318390292525) (leaf 95119232770093)) (.fork (leaf 103915460059181) (leaf 97318390243373))) (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (.fork (leaf 103915460010029) (leaf 95118829920301))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 105015105872015)) (.fork (leaf 131404458746023) (.fork (leaf 105015105871919) (leaf 1064700371882245078263190896686))))) (.fork (.fork (.fork (leaf 1064700371882249584611597336622) (leaf 1064700371365736244199323451438)) (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326))) (.fork (.fork (leaf 4407727) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709)))))) (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 106114751766673))) (.fork (.fork (leaf 132504104607917) (leaf 132503030833297)) (.fork (leaf 1079557465668652625654730358836) (.fork (leaf 1079557465668652625655670014004) (leaf 1079540540559590555808458506292))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 105015642841255) (.fork (leaf 100617327796375) (leaf 105015642742935)))) (.fork (.fork (leaf 135802505322663) (leaf 105015642742839)) (.fork (leaf 135801968320663) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 106115691389111)) (.fork (leaf 136905775063223) (leaf 4407735))) (.fork (.fork (leaf 106115288719541) (leaf 101717107974313)) (.fork (leaf 101717107974297) (.fork (leaf 106115288719529) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 106115288703145))) (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 101716973658265) (.fork (leaf 136901614280873) (leaf 106115288604825)))))) (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 136901614182553) (leaf 138001528610971))) (.fork (.fork (leaf 106115557187757) (leaf 106115557138605)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 103915996946589))))) (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 106115691307167)))) (.fork (.fork (leaf 1109271653573446052925511303232) (leaf 1109271653573455060124766044224)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1109252612881106658073752371264) (leaf 4424129)) (.fork (leaf 4456897) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4571585) (.fork (leaf 4596271) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 117111478853765) (.fork (leaf 125908377182341) (leaf 1119166712108040132263515553860)))))) (.fork (.fork (.fork (.fork (leaf 114912724066501) (leaf 119311307448517)) (.fork (leaf 4587973) (leaf 118211393167559))) (.fork (.fork (leaf 113812943986823) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 114912858284231) (leaf 122609976598727))))) (.fork (.fork (.fork (leaf 4587975) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 119311039013061) (leaf 128107132035269)))) (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 128107668906121) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4587977))))) (.fork (.fork (.fork (leaf 120410416455883) (leaf 129206509478091)) (.fork (leaf 1134023806189564056888371396682) (leaf 1134023806189555049689116655690))) (.fork (.fork (leaf 114912858317003) (leaf 4407755)) (.fork (leaf 4587979) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)))))) (.fork (.fork (.fork (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076)) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4587981))))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 122609439694991)) (.fork (leaf 122609439662223) (leaf 131405532684431))) (.fork (.fork (leaf 131406606491791) (leaf 1143928535577245169356555534414)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558)) (.fork (leaf 123710025113807) (leaf 132507191877839))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4489679) (.fork (leaf 123709085573325) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 123709085573321) (leaf 114912858284177)) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (.fork (leaf 123709085556937) (leaf 132505178579145)) (.fork (leaf 114912724066449) (.fork (leaf 132506252353741) (leaf 123709085556881)))))) (.fork (.fork (.fork (.fork (leaf 132505178579089) (leaf 132506252353737)) (.fork (leaf 123709085524113) (leaf 132505178546321))) (.fork (.fork (leaf 132506252353681) (leaf 141303419248849)) (.fork (leaf 1153833264669796396540917596242) (.fork (leaf 4407763) (leaf 1158785629363652716748094996564))))) (.fork (.fork (.fork (leaf 1158785629363639204299945443412) (leaf 1158785629363652716749034520660)) (.fork (leaf 1158778375661147563935220793428) (.fork (leaf 123709890961621) (leaf 136905641107669)))) (.fork (.fork (leaf 4473301) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1163737994057491022557568221270) (leaf 1163730740281207899548793618518)) (.fork (leaf 123710025179351) (leaf 4407767))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 122610379350171)) (.fork (leaf 122610245001371) (leaf 138003676356763))) (.fork (.fork (leaf 138003407790235) (leaf 123709890978005)) (.fork (leaf 123709890977997) (.fork (leaf 139103322218715) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (leaf 141304224555229)) (.fork (leaf 123710025195735) (.fork (leaf 123710025195727) (leaf 123710025162959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4489695) (leaf 141302345490653))) (.fork (.fork (leaf 141302345490649) (leaf 123710025179297)) (.fork (leaf 123710025113761) (.fork (leaf 141302345474265) (leaf 123709622460577))))) (.fork (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416))) (.fork (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632)) (.fork (leaf 4424161) (.fork (leaf 4489697) (leaf 4522465)))))) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4563499)) (.fork (leaf 4588001) (leaf 129208120270947))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4588003) (leaf 134705812644067)) (.fork (leaf 135805726941411) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 132506789388489) (leaf 132506789388457))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904835899561) (leaf 128108474212521)) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 1208304440598833875863278780520) (.fork (leaf 4473321) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 132507057873069)) (.fork (leaf 130307900154029) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091565) (leaf 132507057627309)) (.fork (leaf 139104127393965) (.fork (leaf 132507192090799) (leaf 132507192058031)))))) (.fork (.fork (.fork (.fork (leaf 131407411798191) (leaf 131407143362735)) (.fork (leaf 1223161534422098876556561989742) (leaf 1223161534459014884902751813742))) (.fork (.fork (leaf 4456943) (leaf 4588015)) (.fork (leaf 132507192107241) (.fork (leaf 141303419363565) (leaf 1228113899115946189564484649072))))) (.fork (.fork (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (leaf 1228113899115955198964373258352))) (.fork (.fork (leaf 1228113899115955198964373520496) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4555249)) (.fork (leaf 4588017) (leaf 135806129692899))) (.fork (.fork (leaf 138005152948451) (leaf 134706483716307)) (.fork (leaf 136905641320661) (.fork (leaf 139104664576181) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 136905641205973)) (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983342708))) (.fork (.fork (leaf 141304224751861) (leaf 4473333)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440055) (leaf 136905775308983)))))) (.fork (.fork (.fork (.fork (leaf 135805995245751) (leaf 1247920940039696207939779362936)) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4588025)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307)))) (.fork (.fork (leaf 139105067163867) (leaf 139105067163835)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 1257824460501553204927940493436)) (.fork (leaf 4440573) (leaf 4465183))) (.fork (.fork (leaf 4522493) (leaf 4432411)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 141304224555201) (leaf 141303956250849))) (.fork (.fork (leaf 141303956250817) (leaf 141303956119745)) (.fork (leaf 141303419248833) (.fork (leaf 1267728283084220674327277207680) (leaf 4489729)))))) (.fork (.fork (.fork (.fork (leaf 4522497) (leaf 4588033)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1220629) (leaf 1286173))))) (.fork (.fork (.fork (leaf 1318945) (leaf 1351717)) (.fork (leaf 1368103) (.fork (leaf 1400875) (leaf 1450033)))) (.fork (.fork (leaf 1515577) (leaf 1548349)) (.fork (leaf 1564735) (.fork (leaf 1597507) (leaf 1613893))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1630279) (leaf 1663051)) (.fork (leaf 1679437) (leaf 1695823))) (.fork (.fork (leaf 1712209) (leaf 1728595)) (.fork (leaf 1777753) (.fork (leaf 1810525) (leaf 1826911))))) (.fork (.fork (.fork (leaf 1843297) (leaf 1876069)) (.fork (leaf 1892455) (leaf 1908841))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (leaf 84122370514961))) (.fork (.fork (leaf 100615045177361) (leaf 137998441078801)) (.fork (leaf 137998977949721) (.fork (leaf 9664815120) (leaf 12885426187))))) (.fork (.fork (.fork (leaf 12886040640) (leaf 548875)) (.fork (leaf 1138755) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 16107266160) (.fork (leaf 16644137080) (leaf 16912449547)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 9866182672)) (.fork (leaf 10939924496) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 105562780467216)) (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976))))) (.fork (.fork (.fork (leaf 131951059927056) (leaf 136349106503696)) (.fork (leaf 138548129792016) (leaf 11678146606))) (.fork (.fork (leaf 12080799796) (leaf 12886106176)) (.fork (leaf 13422977096) (.fork (leaf 13691412556) (leaf 13825630286)))))) (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 14362501206)) (.fork (leaf 16107331696) (leaf 16644202616))) (.fork (.fork (leaf 16912638076) (leaf 12885426211)) (.fork (leaf 12886237248) (.fork (leaf 548899) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (.fork (leaf 16912449571) (leaf 16912769148)) (.fork (leaf 98967723868206) (.fork (leaf 105564793733166) (leaf 11677491246))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (leaf 113261375242286))) (.fork (.fork (leaf 116559910174766) (leaf 117659421818926)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 105565196386356) (leaf 12080144436)) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (.fork (leaf 113261777895476) (leaf 131953475846196)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 12885450816)))))) (.fork (.fork (.fork (.fork (leaf 13087801408) (leaf 109964048269376)) (.fork (leaf 112163071557696) (leaf 113262583201856))) (.fork (.fork (leaf 116561118134336) (leaf 117660629778496)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14362001475) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 16643981379) (leaf 16912449603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16913031292) (leaf 112163608428616)) (.fork (leaf 113263120072776) (leaf 116561655005256))) (.fork (.fork (leaf 117661166649416) (leaf 131954818023496)) (.fork (leaf 136352864600136) (.fork (leaf 138551887888456) (leaf 113263388508236))))) (.fork (.fork (.fork (leaf 116561923440716) (leaf 117661435084876)) (.fork (leaf 131955086458956) (leaf 136353133035596))) (.fork (.fork (leaf 138552156323916) (leaf 116562057658446)) (.fork (leaf 131955220676686) (.fork (leaf 136353267253326) (leaf 138552290541646)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 131955757547606))) (.fork (.fork (leaf 138552827412566) (leaf 136355548954736)) (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2727947))))) (.fork (.fork (.fork (leaf 3022859) (leaf 3022987)) (.fork (leaf 3121291) (.fork (leaf 3285131) (leaf 3350667)))) (.fork (.fork (leaf 3481739) (leaf 3678347)) (.fork (leaf 3776523) (.fork (leaf 3776651) (leaf 3940491))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4071563) (leaf 4137099)) (.fork (leaf 20737818640) (leaf 22885302288))) (.fork (.fork (leaf 24764350480) (leaf 25301221392)) (.fork (leaf 25569656848) (.fork (leaf 27448705040) (leaf 28522446864))))) (.fork (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 30938365968) (leaf 31072583696))) (.fork (.fork (leaf 32280543248) (leaf 33354285072)) (.fork (leaf 2482323) (.fork (leaf 2531475) (leaf 2744467)))))) (.fork (.fork (.fork (.fork (leaf 3022995) (leaf 3088531)) (.fork (leaf 3121299) (leaf 3285139))) (.fork (.fork (leaf 3350675) (leaf 3481747)) (.fork (leaf 3580051) (.fork (leaf 3596435) (leaf 3678355))))) (.fork (.fork (.fork (leaf 3743891) (leaf 3842195)) (.fork (leaf 3858579) (.fork (leaf 3940499) (leaf 4071571)))) (.fork (.fork (leaf 4137107) (leaf 4169875)) (.fork (leaf 2465827) (.fork (leaf 2727971) (leaf 3022883))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3023011) (leaf 3285155)) (.fork (leaf 3350691) (leaf 3481763))) (.fork (.fork (leaf 3514531) (leaf 3678371)) (.fork (leaf 3776547) (.fork (leaf 3776675) (leaf 3940515))))) (.fork (.fork (.fork (leaf 4071587) (leaf 4137123)) (.fork (leaf 24764596270) (leaf 25301467182))) (.fork (.fork (leaf 25569902638) (leaf 26912079918)) (.fork (leaf 27448950830) (.fork (leaf 28522692654) (leaf 30133305390)))))) (.fork (.fork (.fork (.fork (leaf 30938611758) (leaf 32280789038)) (.fork (leaf 33354530862) (leaf 33891401774))) (.fork (.fork (leaf 24764645428) (leaf 26912129076)) (.fork (leaf 28522741812) (.fork (leaf 30133354548) (leaf 30938660916))))) (.fork (.fork (.fork (leaf 32280838196) (leaf 33891450932)) (.fork (leaf 18322292800) (leaf 20335558720))) (.fork (.fork (leaf 22348824640) (leaf 22483042368)) (.fork (leaf 24764743744) (.fork (leaf 25301614656) (leaf 25570050112))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26912227392) (leaf 27449098304)) (.fork (leaf 27717533760) (leaf 28522840128))) (.fork (.fork (leaf 28925493312) (leaf 30133452864)) (.fork (leaf 30670323776) (.fork (leaf 30938759232) (leaf 31475630144))))) (.fork (.fork (.fork (leaf 31609847872) (leaf 32280936512)) (.fork (leaf 33354678336) (leaf 33891549248))) (.fork (.fork (leaf 2728003) (leaf 2793539)) (.fork (leaf 2809923) (.fork (leaf 3022915) (leaf 3023043)))))) (.fork (.fork (.fork (.fork (leaf 3121219) (leaf 3285059)) (.fork (leaf 3285187) (leaf 3350595))) (.fork (.fork (leaf 3350723) (leaf 3481795)) (.fork (leaf 3579971) (.fork (leaf 3678403) (leaf 3743811))))) (.fork (.fork (.fork (leaf 3743939) (leaf 3776579)) (.fork (leaf 3776707) (.fork (leaf 3940419) (leaf 3940547)))) (.fork (.fork (leaf 4071491) (leaf 4071619)) (.fork (leaf 4137027) (.fork (leaf 4137155) (leaf 17517051976)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 20335624264) (leaf 24764809288)) (.fork (leaf 25570115656) (leaf 25704333384))) (.fork (.fork (leaf 26912292936) (leaf 28522905672)) (.fork (leaf 28925558856) (.fork (leaf 30133518408) (leaf 30938824776))))) (.fork (.fork (.fork (leaf 32281002056) (leaf 33354743880)) (.fork (leaf 33891614792) (leaf 18322391116))) (.fork (.fork (leaf 20738310220) (leaf 24764842060)) (.fork (leaf 25301712972) (.fork (leaf 26912325708) (leaf 27449196620)))))) (.fork (.fork (.fork (.fork (leaf 28522938444) (leaf 30133551180)) (.fork (leaf 30670422092) (leaf 33891647564))) (.fork (.fork (leaf 20335673422) (leaf 24764858446)) (.fork (leaf 25570164814) (.fork (leaf 26912342094) (leaf 28522954830))))) (.fork (.fork (.fork (leaf 30133567566) (leaf 30938873934)) (.fork (leaf 32281051214) (.fork (leaf 24764907604) (leaf 28523003988)))) (.fork (.fork (leaf 30133616724) (leaf 30938923092)) (.fork (leaf 32281100372) (.fork (leaf 24764923990) (leaf 30133633110))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30938939478) (leaf 20335951984)) (.fork (leaf 25302007920) (leaf 26912620656))) (.fork (.fork (leaf 28523233392) (leaf 30133846128)) (.fork (leaf 30939152496) (.fork (leaf 32281329776) (leaf 22483501176))))) (.fork (.fork (.fork (leaf 24765202552) (leaf 25570508920)) (.fork (leaf 26912686200) (leaf 28523298936))) (.fork (.fork (leaf 30133911672) (leaf 30670782584)) (.fork (leaf 30939218040) (.fork (leaf 32281395320) (leaf 18322784380)))))) (.fork (.fork (.fork (.fork (leaf 20336050300) (leaf 20738703484)) (.fork (leaf 22349316220) (leaf 22483533948))) (.fork (.fork (leaf 22886187132) (leaf 24765235324)) (.fork (leaf 25302106236) (.fork (leaf 25704759420) (leaf 26912718972))))) (.fork (.fork (.fork (leaf 27449589884) (leaf 28523331708)) (.fork (leaf 28925984892) (.fork (leaf 30133944444) (leaf 30670815356)))) (.fork (.fork (leaf 30939250812) (leaf 31073468540)) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348547,37192959956870736809992,244597423605448176702958263867608043530,244597423605448176703030374238472605707,297767599082865471574570125482344321040,249914984625695158228834904699001540626,337644439144631823594504201035474407445,20771693305280312827445610525757465,297767599082865471574570125480465272858,200727545178449032575217684647669960733,24942754513920461115422,1911588589766211018007340781605,2535586541190792238241093783590,3644649027684030516660369002535,305741587804228498985678562294759821352,204715715923834479875035254791665913899,180786690887054981592196098807461842988,2795589178279578608743152335584827031729545696354209435704,38944762041267400733681391961641019,252573765135816230549585931142220648508,694494260031045305145744858446818013425355408697495633,30830520495764038548345119040770134,180786690887057399296261342489443831896,2341300876828104719811335405163223560130649,180786690887057399296261375476134842459,4536095224758256227553485590620,297767599241321796603098800669432221790,29856974738307891843248747082846306,329669314529127012267222960764056244323,40161567950068951842328705229721702,334986226631124635566015799560618381420,11106903696869901902261222961247141354125136002,19148823191266106692505162491793611,149553809219899393988583131637986627934,3383843584024670548159622452643726438366155149041693754521074175054326,51428221709610096427812185760302061327047781537555602896851455]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 35773676879667017871348831689729246649562707261769070875532091546117895829956646931548115830478649842474038769677545647456376271920894802728106804280401696511445645982202980675766070399913109266063691378105597816097974797873837864163024309778788179413312120994059751140258358523433276614044313592492128047762480666738481713004587718925382983824001229844995960908302729444228855662644957334757453491567407297814116078390048893747551087262919356916547757135477913325823981436540466491132858489638210872196065461067886640658324414290839881828846530575823726195623592543212351850726623818421279338018015700909507392062600336349115757137554631734780854986164062009285883007487848680917450715179490185772456983360416128975003532742351825584894822419371729963820178406702417607201938930679583692511597366999659751613801450084899323117243735367002066922170671485268486402999048114879260705827485295901792453094790417611283965049390276488646046674042235996092209460785745646031523253737753419681013328554370303778706450642022055031467166838736112594724542355757843764798051079431819009380686063439141047330201635410859456234557897144546393018420841579530102372150431226194975834520255241048280097378295853990868294738866942664093438886292721043697027365971989971295094932258715701478586215047893576639589059743113529318277570343012878453213282252809243121858981067724772941818536097299945304868215524956831870313336291707904693366811004824458751550058148049740021102677055596608379623710569926534255335727128190110970389544702649528869784896848957210987346211589883859448771190554780545048834276580791742790648643909205229350658983464434947782422829968842598370222768932787212153141016254526033071438840845970804545836158312273632121019596120771078650161386377401328218367439173827742099538101464282432538120866247024358998891172362877259902857712917761481521135898294497412628188706132205120717272673675215012022061879336447843026068267299511710640990812334490650567755173504760556494692524028872959361001849292673862665530717842491403367749571775132920063874077075492636053285010906335711175177111821216887250074611324831573835740795106523878573623261244243302843265778408805969895531435629222876369226840043862080713451717201883638104178732201860395391888760823230191008601870336959381522789514187149461383145053983111802154565078083702512428781314255469618827257707714067685202625064381843533891908443669330375353149792269355613036328147853837063058050433710006360741696217989181065619506167526995267755290478425941471716647916188995366661637019714901735333090807021535118736794268695920542030475245907715527461414306446283980880895602889049868257291357744696342669329357916888410043352268413096153124359237360819722289812349322180699484566134177727272966453178233467439793594879273174144097782857060385400146781699968608176422613710719569438897549474427232444080325500965184237327656903294311612160042067789104286490)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [22068687851214777970012097658524302,40891873363221060489675871935042192,43567269502090665129625028923593362,297767599082865470393924452771432501907,4753999269073820604872522732180,281811994949073091083036218040371122837,34400878286054996355003299541553816,271180767299607057586199107654264820379,140940972700,145237709469,3644650234838908657026756776608,281815159004971260743622292214492959395,3644650234838908665822849798820,147387617958,42269670743487100654289191162679978,29856974738307892383682901658997419,146314007216,139865002673,149533528754,146311647926,281811264772426257750606996552715342520,27304225998921011303098,3644632100508856551023087981243,1287211731688800043706501192404475069912759643485246141,3288099320137791868688260272830,3288099321908733349556975440575,1484759985806680735895459857299617038740705919328588481,2991094064391856910206391096003,3268289863133344097525284803268,34388352219162156208838,304676610768885474111001287,297767842709465202789834277438361703113,265862476112590165051119559366939251403,265862232723678548598829126245079847629,34401264525765547754731697400451793,26936109646286007343011323707790036,43162096766047774152942870219264725,2308641084901010426155525582032168899842774,220668398865760987745790957904384791256,43242750948432238402841872903017178,40242836255903469238386607994999517,29858083935000943687662457752916703,271179793743935201531046476141237637857,30830530399284353119650688324735714,281816538773338266188432059822844941027,3723878398533908730527130325738,265862476172014914599720371986606068459,297767842154862020708585894520412967663,265862395022569459364472591800288678643,265862475835286759219624245176182510325,265862232723678548598829143839681811191,32454242362093741088905258800255738,38944454997077333360948870497735421,8378060198302467063055217406730573033199519916369052170000119136251348941066400324021236035490559,4912455596463784758257670165249,36348583891762914624395108503524098,297766625527204496884829701561064100611,1022703971083973888449584828700562937855784733292057801295620361698437622575575689489066234629,2504627776457083889428273678758212391047946,180786691213871151963536491380830638859,38944762046103104066176506045403917,311059148824479106845913790120268010254,34887794776707811614253449079100176,244597423595537402833829644264231375633,244597423605431251003163465779297948435,4952060006904763897976056320789,42594189297145527381072347183256344,281815565128544398711162796566763541274,35374632025900666463176820036080412,1436882652777240755006518861403308739207581226020246303,4575714140242945341170752361248,4912455596463820795857493037857,244587769029903480873579303445681705764,29856974723800339286011030179058471,329669314529127012267078770800868201256,44542568424457712653901311507501866,200727545010123037155373195676716569387,38944613459447729001544549563110190,40242836246231324181125711494943536,41945152189828673927506035142103857,566724052840112661798695573385947051093143908959630135672874196451234916024828907958429842051867952288564,2733473160643470340087429075765,30830976061325863755319075577107258,30830976061325863755319076650914621,37321971173552990790660860997407550,999813279286761791826310117152228161210990778504024897,2693952182760441666778899551044,3268289863133308068728265839429,34400779250852148744550678072136519,200727545010068633427437175704557556553,4068697933341232906564384954159574296609284757397763080671151048692020235560293195,30830530399284353119650679734309709,2911758290802529200292499755854,244597423595537402833757533893366813520,1481023850745307100354381416260042962178897,1101580559825538042718301262144090851154053824177017684,30831451429092023611769017012228949,26936099741556029352577140663915353,265862475865002157194043504385235358557,380176407275923842260080016913644009504578146004177758,8377990925152035235021336446011216292836364971452943707474339948338005441851697737363358300443490,1644360053834124834132871930343372253205347,180786690887057403723516010550748517220,281815158995077412869076046160164295525,34401264537855543892709526683784040,42837340469862738669863241236419436,4061287239630368194355804661416163938146842512204629086550754303215064546995868531,4090930014475121140384238833578388042557279628279033070944855444721090308183692148,45434994447018386152554990564086645,138791064438,138791195511,138790802296,138791850873,138791981946,138792113019,138793685884,41944676733798531495709248820712317,41944914447302065171209562179834750,5120248157181329974775091893119,139867362176,145239020419,145236661124,145237971845,145238627206,145238758279,145238889352,4009412383651727014507516609835126087788410525248955111882948765679968713184646025,4009412383652050538806044860132271755428577559074422113861077305579519464917177226,146312434572,4039055158496479960535950781997350192198847641323359096277049907185994474372469645,42593713841115384949275560861864847,142014452624,143085048721,143084786578,143085179795,143085573012,143086752661,143086949270,143087014807,43242988661935772078342186262139800,144158790553,144160101275,147384472476,147385389981,147386438558,147384996767,147386045344,147387487137,147384341412,147387093925,148457952166,148461097895,148458738600,148459787177,148459918250,4098340708185985852592819126321798401019721873472167065065252190198045996748116908,149531956141,149531693998,149534315439,150607008689,150605435826,150606222259,4157626257875491744649687470646246609840596105620975033853454473210097519123764149,42269848960903835281478738002482102,132933509403897990269499990891456271287,42270086674409139736314939791774648,43162037289307330768059620097659833,8762595218031459531729811590747066,42269611266746657269405941041075131,43567685481380364176538565123380156,42270799756893072633023721590887357,42595338120010274713030112283136958,44217594224227918884573400583508927,44542112777886345611356556604085184,44866631331544772338139712624661441,45191149885203199064922868645237698,44542132587345121000604190248211395,45515688248320401180953658309940164,146230658288971620890431637675098117061,19148456740462739700920832449975238,23366871025121762210432779341534151,40242836246231619887554211526120392,2994147345219181252555056737926496199712178443634180698449054155685252473891853257,26936753373896771997326899487871946,37159692081219635016118158491751371,28291976046103176733013186199760955642955823419141414760840273275303089420693402817484,37159692081219339868212979138925517,32291636424574613711617968346076110,3089975717721452691906410320847,2614616411533125878225601500112,2614616411533125878225601434577,2852329916837526664636671988690,3723878398533908730527935632339,3723878398533872701730916668372,3723878398533908756916214698965,5070913132336882697309108835286,3723869935610413541557664486359,3763492480381300689683561190360,3723878398533908756920510714841,3644650234838872628229737812954,4753961791930654664802058638299,4753999269073784576075503768540,4912455596463784758257938600925,29856974740725743914825768683082718,3941811461496542637806823085023,3307908780684068547398021354464,3307908778618033211142551573473,3307908780684086572792720856034,216680227991626147811965585191812043747,4991683760158784831759117456356,4991683760158820860556136420325,3723878398533908756920509666278,41216362200272439403626001102967783,5031297842006212819711761978344,4991675297235325671585865274345,4991683760158820886948710454250,4991683760158820886948711502827,3565412399737351657696087249900,4575694797429831507103957062637,4575714142308998702820923479022,215350837716757361802056456785755214831,215350837716757361801984392577199215600,3288099321908733349558586053617,3288099321908679299764377228274,4555885338949590164649665762291,4555904681762703998716461061108,4555904683533645479585176228853,4753999269073820613670764811254,4753999269073820613670763238391,4575714142308998702820921644024,4575714142308998702819847902201,4575714142308980677426222142458,4753999269073820613668615754747,4912455596463820795851050587132,4912437462133768681051288769533,4892646137688395506226247963646,4952064843050818288247933375487]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 670147414577084244718547321971194945741540394905599631200770526763766308721898767489585555457794213871396718469969943055546243786141930961894421891294812589178393482454174324099242699510766207824474088357074799354461045821421684977274875078771646610084311191018160599540350870032298208869541686537336724046341265957640349260119164100960218753847221441812236661008258553856017821151630734462879742057165585525180988096926132342183589348352932933568386789499328931541964467914118323438759298836231262582685241285544605931088835892634276738892134369229900338025710691230884667889383035976233149849984021011137053012095227660731492030043687928474138495036485884508240066839108173541136088206364392345526710785764437964796219543340463607793737747150473024611722843342484380470922382219509467785821704830779051533781946699440023972720503419747132144776729633960472849054837624976444720212594486223161911928328628463580037944159908285071506652440258544360206785335494781275432950508496621624073340538424006168691042032883057122725309084014809106263752826232994658351590884704294920794129717770438706264207082890042775357043162894921659413613158409264749820923505966707744702425120449635393330649051150521659074991991308741815308195367508086176501703076323523441490429951089088046920016301861266685408406977759104575003998246862535098180072910362866225661726397533500533611559775076193785898085065392818056519325173504370746909223805872414204634509667401023690301009088117217486602459269858466271822169217371488653329944964278180813677016702349653165830918566292569314888967288052756936425280704215836453057430941891109832831834245709819042020748464821526836233886310992958839552396585040730104259440802598968581594521584689801899387721563698102893408474511755121182643325738906253298371883877477921758581113609849694768756680253560683164998414609126383101990463799035688986473412962833450575348603763928237024464895429143558590826752805634459002829811302152933307323956290608493001075867013989918865086159707181970881535760185612645114595053822322673078347722541501085628878284145126587619375530838226162786157441899016357809920266269096033989238131053586137119090455041503906550413570498564445517361251458728101148319011075699485500271181578539171113852564733106937987940354053500009641342370703023590603699765892811967752536280366165595627206834915564614302867320547203760348835167683547620922468943107372564286111974851691024993651633764377671939335915099821641609145220835435011831175894708592650330051980311664196683649329020019870071981044958577259119513691687049079088184777890176937639565617862938893252184000458003279349098953339543946217884913060333926962809432366323438146042128321589562097053145956296492516169065313077153544729585855688790903197713205211607270146422351292939960327939414577800341508221958748785876361632736312449176668448828596490864567056262103842432494011644745736410083050133706289460638256895485990131355878730425416651639253299188547881118496431492789056429253829160280659526983989850216774757730750067863552989698209584373225750314382466750835829506515661143922578915951792062146308869595459689779974750797182681607945881378036465687372592913562455478985377381127673160437678232531970116254238346376395156564010237095715681673455084825405377558506842510931060799651818652033953212858920473943383636282543370596654308571520362349490332503025407343486657073040389552228113087172414672437386265482363951645009427648262093627918642909858475341782714744808211035732223484949975701906637138541933281035381764039963666812484337417891447537023487093581685272701509438613934058604047213014480532918782726342624007521526142181255246478695768169708137957577020670468723495797153247589789570272730826494725044556913366493241354366503681383697230464992390274554595616464269063508310102068334038290407801920477004992878187419741248080742975777840999784903051907183804799287669079337636599560272684317637004004656683326953682857371667195343975000656475986725966351581069432)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4833217762395335503453115126784,4892646137836059539611007259649,4734189810298395324043813131266,3644650234838908665829292250116,3307908780684086572791647114245,3307908780684086572792722691078,4555904683533645479586786841607,3644649025913053013600563106827,297767842709465202789816258641805710348,26936159182022499016046890506032141,281816538773338265745710202053815702542,305740695368295163999969028906449015823,29856964829951874714095794441851920,4555904684271605314527447880721,40242836246231324739633639013782546,4753981135186490356633856152596,30506011848043778176238358955201557,244597423605431251003163463579737822232,181245115454917082018488752111769658049384592708634,175400714450346771851381695739424308123924785665051,265862475865004575045682733644121642013,29856964820279139505146324918506530,38944454997077481061004461380473891,38944771949623418457329287430149157,181245115373247317113187939999496747845973966066729,30506011845625926320801142173078571,303081509170366728758077727072353260589,297762730957925294472843897109504594992,1341088527779806512478786399002533896846022052727231542,297762730888598233683335595109912679480,29856974740727514964384231824331835,4009412383651821392423410538263666884497116294173324627341019434072105366249018429,18057492944369093040353259942485267928641268040412917343735624023950627644581914986983073107940417,4575714142308998702804813321282,1269208223501768491333106138147081488740622198088406083,49477433819477179411165545513860360103719443373741935590253605461943391302,265862395022569459364706811967606887497,37321812696675042520708286523020363,2814898823222011153470953464510555282019404,36997413005813602061590891610772558,30830530399283615249872336041448528,265863855375867962913309200399693517905,37321812696675042628810070742701139,96427563187681249660379117067344543429179911622976408907060312,372203474579307724337596985681841820762,38944762012251852933385782236812381,253903155390880393487528392234463106142,297767842154855974898752072271423083620,2308601204166914234778217746422488242590821,163707363415856723432928767806787417432286672884841,2874788520043643710325391624171279861748842,30506011845625926573037897893188715,4061289051752983367499567717524944472155449876475158549612927118691108610374898796,40242836246231324721562065900442735,2341268975356205881830385713793776831861872,33330773469932153114462444606161838844460978429743200423451034084314737708593258435697,4061289051753226071194249808810132119335031172887890978239428743553053213462893683,3763604910925408855148904453238,3644650234838800511252675728507,40891873363221060489695665292317821,1022705463478775346755499740649817970632497714948243565637133576325478247284949550560431051903,10544838505996790878585371873455051089480949450164382471296,281815159004980933183323050757386933377,8141604095638547892120304075643675190909192072249525736583,4157626257875491744649687470646246609840634219904931818723267150382222942749856905,3288206923538307164594506208394,26286993318060046824709804441834635,265862475865002155865607695309296112780,36997412994932088985341109347816590,3288099320875715681430851163279,43486476661956663344217073532376208,32453885830526723783090145503745170,281816538684205374434173162794622653589,37159860451945310204367207345001623,4098340708185985852592819126321798401019759987756123849935064867370171420374209689,1022706458125262989525678678103491332894753580861091803912427605133372349660986539406580257949,281815159004974888111430989679873496222,38944732330706457938591391767598239,30830530399282434370021244626441377,101248867491562818833801255342198914292288746921722165474497698,372204042546194121397460360335843202212,32453905642403350847595833979311269,372203474559489802933572223882201470119,4991680133381362016668612301993,281815159173344405303593612030386640044,303082807254484882779267842521732224174,29856974740725743986881163159966897,40891873368057206490011954241606834,7405832655303098032860191660972618321080153553078332101812,4575714142308980684023291909302,37321971167507623768772758745552055,16414829489969283978913743081716961676645405882,150115300918572582566150662162123501840550279673800218734131722936419662155464166576435293664329340091,10074067360963493659926700934141623119044393853440628798166650311135996879741912304297668202058961888858084541,297767842749079284194486322639906280639,297767842749079285079930038177964758209,30506011845625926573037906215736515,4555925234239507208155616023751,26449272401930183902095359579624649,2439314162932590049890596039126923661972683,10986197228342924286786952164920946239588656634132868371661,41216391921714895220887385137386703,134470283546630348015702813886870229444198434116819,297767842154860811782766282090261517525,163707095806940261822744489964713272613484205708505,2308629781919647840567095672794138992186586,297767842709465202494686367860962366686,22068687851214777970012093631698143,40242836246230734317731287641003235,38944762012251852897356984680977636,2814900155290158374912647394560452309619941,3049094187148236516265884678856758157972710,253903155380974455616898176337311634663,30830520495764334128664042811561192,40242806545342526317200218160272618,40242836260739172444787531461334251,11330096293040006539402480719477573655202960620,8377990931120703362704730290080811172672697398815773459019438127967001040697115160284089277486320,36348613544293647046386061483709683,265862476172014912385984982352971142389,19148842992262549350840910433326327,496667228191068470039597772724557409254063080980410632945701387272908774315257,446096283949101959950210300,4009548080377846353862243977572858921371517468507337867580362690857295169442813181,138253991962742876746046859520825103615,2337505251030925999026462627076,68632501707734336259514360935422575385659812111989552464423093195843530754949480529043374517593052421,2814900155290158316873581431276759979201798,343615741612568149783125404800753407239,54886070793262788775484870613063992868262386158929403565816630822260970762,3644641772358171363418626856205,29857420391886331842123347839522063,297767842154864437379381268491500786960,2308629782487614741473922008970908514129170,303083537579696609788990885333387449621,297762730957922875883280852911151650071,4157626257875586122565581399074787406549301874545344549311525141602234172188136731,18324491323859206800658971139929534650960382457383832964074332533726765171035358901856932021409055,271179793743946081863423007803809994016,204715715923878005484186006542571312417,200727545634048443732645679314963469603,297767842154853557047076794422966359332,993845963730354090201080174089524756296421469681980709,265862394982954168886535065768265520422,303083537579696611560004540344373089575,281815159173355285635898075109173499177,281815159094115033863545688613008446763,281811264772427466086040704641112741165,949720403752561999579436980494056660337515135205256082117996331824865698626966379461355648448847315998002,29856974738307892383735677410907444,1644360053834293268931615558167771929417014,22068687852419423748623281525495096,271180037132861326126063841157587932474,34400957516636542958292661924271419,354244615769565360657607717522465985853,297767842154853557047076814216054707519,2308629782974481707271758689410057663419712,3723877189608053087101741962562,1022703970719723468443052252578919552975590257680103459656927992529785898592349605685145900356,30830530399283615249872344632399173,29856964829951874786206165037913419,353584464694173729691511836379152717133,3763488853013491957046961411406,265862475865004573717246933364547753296,3723878398533908730527935534419,27098388727737259745465289083917653,3644650234838872628229469377879,289791500624483086086589599843102627161,30506011848043778176200975827375450,353584951580955029456525739244800513372,22068856289649154070303106226591072,37321961263987309521768161523144034,24503042582760059558288850816505187,1022703969626890690792852255572324159183005036215822713673528139880609526352972051167407510886,3453610357190329191041648706025507280634255788469410981547884921121485075418191207,34400878286054996354937320522388840,350936555684355638941192705867319154026,697754600885477211883748728502318361967122274891102690549785204076,281815159173344405303521543444453660013,8190643994598696187601974161605256366910374977995456976240,26936099727048771907200412662764914,297767842709465203527830141179799803251,180789044280397931634582743388680099191,24502874167286566609022247913330041,29856964829951874786153388748281210,40891873363220765341737700790408572,507522736557066863360557552569121900615307142042814435824400535773650630219134,279024077849021697082368180515401603388481702466797430399770172175085417063950640531903872,10986197228343682724466546440596937436988037650616274916739,4061287239630368205875943745920128402591903506222897774364798704917491385854334341,29856826167367962137818615895332231,30830520495764333570149508827223432,2308629782568744379888528690664498496017802,29856974723800044570455812831876492,8444846463801155415157907804313820890762320079928529022417296176875218163595034475088590539068813,281816538684202956582497904731738084750,34401432877147376757435356195067280,167502038204720104756529083238304880018,281816538674303064078745417750848738708,384493641742418405723013380997390998521205124473931574627697636672177343567254,2308629783948037364619671061099467362276759,36348583901434320983144962203850137,297767842154862019085020181464122135967,271179956003212031039719917882912282018,271180037271499730046202059476307809701,271180037271510610378578591138880165286,35537218124944732582975341588059559,2308629782568754283408842757536114598483369,297762730938119463065245336917692650922,297762730938118252958780025388350313900,29857420400348812579478538015905197,30506011848043777960030392468411822,38944762046103104012124512275961263,253903156331714823934947451486569698736,40242836246231324739686423089124785,40242836255903469238423998906766770,30506011840789485172573072236778931,38944762012252443247195142530569653,40891873363218994166107038874834358,38944762012252443193167342312887735,281815159173355286373839906644562286008,10397647096151864660438971959723442910596193854089727579579,157130338172143902267518732275659071711016882804157,91719264188663427228631539353944268065894226204098,297766625527204496884829701559185053123,281815889340101017096033337210219795908,219332924006678526883104638174404875717,297767842154864438560044946779058640327,289791500822568000662839593871653606856,124841793256283331439216978043484930587356760672523729936145077040985139561908029371979209,204715715923878001794837172006498735562,2901971893439053865579837921443282954589647,181245115454917081531403911285460973971637613630931,253903155390880393487528392241174222292,312388539129058453798942307297140610518,4991683760158820860555331114456,91719977926851967708317700720844102373570171114971,281812643986184034713948628240204830172,281812644075325390720066467934923658719,904040344814216246511890287541567807235314452946589152,50423198733247154329751027991476526934453061065249963870950895,1022707452771728400215386753326291698879673510799345102944806910738914094059593982337864209915,2308629781919647840565619933301245562066428,22342411745100633611000800111991144398401419661627167014608944053082932144594507535871]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 70451316660391092090574733516470698297143904271396154438603259607610330405760975724343471807328308405054169365152326253806102834688300986630159771737469601039070894527467665995279382967889112076757360586916908582728795742190077722440452900015792389695877727651401598610268369972559057232111391265460586135041715215437278917284446357675715273234732872819407496246293940259670314807648850731615109109508283205881691246356746041145796618664233255939851410221247768065106063541946112377576465931129470349951548600254415740507225311955150513986028717503022322420960930217350844936031878653760388434358056315631268330492636523081051318850450386158255954221585901914366697549749390740101783263306739127494335066287867777794477646930814388578478235962875312422051450941122881441637153325009457340026523762122960791277836760155885179539849381461088090481726713625929557405048487044820735979150369051009657449571353690016889553977317824729092710700422150079426200851290777326300540758328440320416724459739952806962055952124874820573232348916927783278171023624266003930913243190839601652230164616397942929727732749731744879324926585287881576727817744983551863283634236869757944131055746877292652718423231417785726458613001232951501952703485636659248529671932864577406980646457009157673872307793668552428317622337548621523898713317275422486209314018193526263050379885687049782018480914444964421463095435680855947917609298367187786439561055868762375625006390426713503438052815320354312789093094227680631248531035917523224805848754865855396924858800385303100507586511221555373539921458757643846067338551137863848978928595362415150524201767058239547135182939526487442629294943409149468403732559231862758766456756094353554822214016662387365573741228727431851052311069088286505805300928220528208554035114888653814072977675547543386128319788844365714473497159205650359496004861539407548901457979084394898219358277970667950872898889884662111329849595893439884966615138940070460483800099428089266882110969400244720220730681659753671882751650155103304689218887243234209183552107890469571313158679401756568846480396171252197219836352895422884109051028583300383415398925417464810685969787274031097832928490315425548475873444871792168530733200773043289816582398102125926881938845782257300452031442412717535831538088628622435539943225303320630746135057022954105462677173456249088113931358328033980357474522865109372270602910423656535564500296387994671115931604626127896798171089351263346391944093242349513865943366743199819271792845586545944680094460941075618512038731524027581664089905585033869466302661825655570358821726857386960973820636069725840067490882023805927476549804456973251385414337059823566520457819699650464968687172656108342157179244434775545153408700615385129232384478456817397110659989986452517433308204409791670524689640310379239874899424732114859067290299711465161513512185510962956435733909468750719568717087405409246863991916567914788023939762383856838128476526993532556457065189974291841080824928079893501516148920910597513531240315920036182612035101253265589823546258463482127776627143683534677138459090140897881170401758400728362912561676820849753512213794718916775914556040311679999092913061659054376351524240681975007079348051408430289584678258434337723186637917896061166344522552516693029606497362561488097254581949195487697854038604973051131798618443765352533385717415198736400299162994200537329930520171333658824800097918956152654277808478881980582847405322979061066557620986972308010072252576124710904268268775457648360648256334353977045032771624509518013902165401067538709863335958034729634266467602299580605178886874607633894402796351891905993601107879059015930558205304651961377166077995894288845868543028335250576713222206275595391458878768864007108532694726739384414430921251307190562565460475051343791270656238663945239764101280293828073278713012469271779321993550771548886259523450680257368638653934702560790)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4753990806593047240681904969232,40891804034950016888066559675471377,281815158975264327168581900466495166054,34401264523347253393620483181909615,329669314529129429085700331937922979445,1022712426975604820747715539847288258878963564812637384923847149025596585738334202768882144886,271180036964489387983389212711083316855,281816538377193826396929646011731940984,265862394705648344612942549387177367164,265862475835275876673440246468148991614,271180036974392908297564157524103140991,271180036954558061341822885191557486210,271179956003212031039557772898600752771,4912451970867007552095396337285,281815159173344404860799685675424421515,4753999269073820598275452966542,30506011848043777960030401059362447,30505982130228837633523022038734480,297766625527204496884775658363656607382,297767842749079284046912370050229868185,271180037271470711399096540311254210203,200727545178482882498184913062997464732,33512898678580192476400663904979683572042220769798506102001631351940578480132923332254,271182714648602611815201425556213864095,2177924133907869592566920800272141586536096,22068687892318255800852101250422437,4536115777825355249546074101415,54455112777958980425384,32291319492581300620417374741436076,23853123972658047144816119916893869,26286993318060046896774012997834414,203386325559850936588295129537867519663,3288105366537777359709937374897,3644649025912980896623501022899,3644649027684030461684249826997,36347989618887069755918813199603383,36348613544293647046421249882330808,36348583891762914606380709994043066,29856974723800044120025480812861116,32453915507237153225034192329905853,5437272044353652465894066198206,5159845313771883211573554452160,5397655544949697129464526444225,5516497788721093635854842369730,297767842154855974751142090884727707331,5159874335076400882013458011844,5199490834480320189646515672773,5556114288125048972284382123718,5437269626206829298261298419399,5476883707463961467058070394568,5159816296010221388152397010633,4991680133381109799695511459530,281815159094115033715935707226313070283,281815159173355285193176217340144260812,34400779244806634040597222914266829,297767842154864436936659410722471548622,2693952182761000181303219721935,29856964829951874786153388479780560,4991683760158784763576779052753,281815889340101016653311479441190557394,34401432943640363051731204000978643,4912447133983047440458673821396,34400957528725801118401359754041045,281816538684205374286563181407927277270,265862475855098636879760462186579236567,265863855375866753692341680591165986520,16226640818596233474598515771610841,22124647872710854139793449264175849685822740186,17850422154415481065726518270891739,163707095676245912167810699408232620657322509997788,1022706458246761320158388455960505321038648371180477918651516186068973795520518034041834051293,265862475855098635551324661907005347550,204715715923878000761675388690687989473,22124647882680307497095562130999490004940756706,16414829489969284127477428128339126327112668899,1341088528850454624851922841979053470536624866415875812,1022703971084070234705167271738380270101647631691378596071708269067607962476855827734467974885,1341088528850547207576482719795803471126791082954987238,34059274326232235783613251323700282444864673765052887995240459902133923890451656742631,2204283806685680302777497551572908481779159925228621461556178320558228855940232422552784606952,1287211731689061386545984753071077159515751818330380009,993848156205877428237179536917616913653569662451259114,2236790344233621635742678115947762424320593641587405935025276739125181148242517867756218750699,1269244030291975666557491664586777901715683176440403692,18724284065714704330850776427121486498133949564111030495490750483141879334591162708724964783560430,122047519106602082881585457265569086092315010897648,904032306555553959089378864863612351303845885512193778,5729401733613018738688709896581020527549553422046417664661201433663221,26773830569670458164952863059580663,8762981469831269181649889574098680,41945072953197184699051416328705785,3644641772358171295239509677818,124841914813892276059860404144916547427496191043641591215442969223512701957028674580780795,4753995642296199598409037420284,1796775313462710492229787414868481536005885,150108459076946522686615265363187890784310071460229690052671257844023544486353301837029751411650598656,37159692092102476203906832300873473,297767842471780716280275107762575251214,2204283806685680302778270681965129472245488817393618201268427135783908249007538636509951563553,18323786508416323510857010032289687674135746598186782872620722804315411829496479425681895372101412,271180036964489387983281088936362645285,5279133646005376947520297604908,2439314162932649479474962384595137332680495,40242836246231324613532849448195901,244591987919674398055284643804702349119,32845106246874947702858740907868605142390908808830825672435486047273032576852632541005,50423591114967724868212251405099745562073392083577704189007694,2221506864029813853147691788967612498319183,303084186547469613035870263197219166033,180786690887057399443330880924664698706,68035213475583101441875,2510072291406805252759990792687187601561428,1211813463683146941646261969319742419907793530186194513702857502919640211131378276210715810522796781213536,2510051023758872694104401504627316726437736,166125996972115302114244369519642178225704637161393846563041659420912869986079104959616875,413066844243464000166468756619016197426479895353356015225571383149,50910664897509214322472094547784003873639035770099822742354567000661170037,50423198670383584224743816261807153997229992385894348756359031,417060166934824409863309392974745382824499330933999227639938181950098019456889,40242806545342526425350395924060026,3416556888192649214892124597271087040556186805458512996423045804873614426880874365,5120252998197883295245040555902,147926181205129657550691637878788222977810066722603949862986291007956397779899331376656664551508940673,434248607576855269550198663308355864393711284809309204912436705206915504019330,50423198748218046797786819393103348642058865556766999652341635,50423198784140295541743082219631718145392385896890165626148740,50423198784127141580970414075904507380026680499028037266052997,50825570825323395484227071972463991316671470679341919571810182,50423198784138103289287085865254412618143311472360681727334279,50423198748209277341926141299025720254042709746783406488033160,50423591150891435113805845134546318750239628706720526095357833,50825570861242721224908672993155953450339558453425773680531338,50423198748215854545330823038726043114809791132237515753527179,413066844145384280435350102333245205569684173236654276952487892876,50800236955967998175052364578976408127690063990692720436908751984411285389,416155541291577777652698281492262631849903300550359277578637658500557295589262,413066844390601533213966065152830776217661243740925032538184095631,413066844439629415708009037867237579194794276751803133564768491408,37159692092101738279995128829876113,413068853210276428874935823007847517277344078122066216758854031250,37192959747954937599891,50423198670383584224743813602702125320081393124713916154517396,50423198670383584224765599650202077198555139975998223043270549,416155541291577777652698299451194751372038359437238501996323404032656383678358,50423493065190508990411531847374288055645981858906006648788887,413066843949212878583103313706669887952634010662778298445533026200,413067648006725273507857188404864997220640519709650818081240651673,238743081202320971112009409444925699598736498792641570040057964848469856258658405576873882,2964504570374280026819149768223273392993382523870343259370883006012716627347904411,361877999313266604836321993191317552855637514390685094520851012659113101891484,361877999528985670282829248731793726194228594123469043290939131171073620973469,434248607603818507226537484348981279308472995473233767826888874538161688287134,6201200800289037754301512180349009725499047981513565605117572777514911,50800236974069552764459938275194779823508455581169923858183960667232671648,361877999313276477863641400498916628448999125671487002621928143598136851699617,29143442715030121007197389742400753903100292820747270017513343845246776648861230569378,50800236955967998175034403089229020663551070255019845497667935487441246115,50800263958698788274917823574534404581499792441247457416668618666097776548,53008822789676589795268866267540339422016747035363433386716777278493431717,44174560463045239848174856131524156034873558407139556418253056169852016550,361877999313276477863641400498916628448999124941280585989106914312338255910823,54775710294373368084478933084121813436812507443028460654662129996744890280,227087114043329435164436054739696849850688236283282480283143904964147804379049,3379503419968086284288180421599409946102247490235915808992361061934815300512126890,1022705463600288498774858683692976446299267924014579522358741365352320807349280961776745453483,416155541278097804319122994519638010096974426506152616799791239068853818628012,417964792712870790275052215050094816668265417391805653133016216253805525997485,416155541291577777652698296458039398118349182388184495691129007906783499655086,412537038678162819418256739465974466748362639845694640945257859246631551244207,1043087262648069960805498516207427279104463824959216399537712139042051919164032092765250131888,1959753451694965156727820102712472204226997520380444645405676701795919021417681547990045824945,2964504572141450610957539905484106897917345279254324995750952890944803051400337330,6848242816532929447721927463634302194865829353082651356882689473124275,434248055302308299052161415920845728746150557839280134626341492046849522276276,60628323753793943917443260811921664965424281625794724765062313541532653493,412537038448991752407769752977645693739710523782436106365125190092565484148662,40242766921589124758391021220960184,412537038448991751805339634860567379724678403464980577256707238971752278398905,2177945402042579981707936028535229224818619,53008863232888001370382035099941793807100543791696169479591104358814848956,2482843722555667435134981601133584575633341,24989711416489013764852949767591871,281815159004974887521045105129060308929,30506001937268728167679700815878082,496667228191071761048712415137372380780888934111800840115651719765231393839043,1481004571746467187767210688394810408146884,281811021304280432974074240026029594565,36347989610424589054654002088646598,36997413005813602061590875504646087,68034781072853395576776,417060166840416876695007362940611065447773946544245850220555187978714091886542,8459249430213748913784821681931420536319062293510038425167664895000378841943606820138946391511638298591336421,84330532141341921963098436888332977779490795015521292272315857980564836186984526050550174887574692973178031020031]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 123217690730491557229587525891983586953979339137184467311268232309707511585969996409577336213641173497083351561154533923938143966464240955167998637751958913009726525358556498427309064370178628217905552926087417512930285321514645946086514128241456159413706881534249024667215327753875339004209487436148820028341807422036861744341141839998911022436871592007115776853973473208601638607980183471136338061818759923544053225527223104945745472339056629145798195721700958466120744144727246208087653233566422526352251996687605593715589573768658162884208436041219189811498086140192312207318565783405022958845338958665915814048880978488394900349384577514373280365650688151772403178280319302907643452703096226659872156834108896286234462470525002436825243250376200804534450946297709305851274574575340929440451413511232051334788671363544967054967016794129791512935347745551854628533352928381385786555537952296070803295552502563147289842804094278653634625754641024769302225629985541474306584605764411732981168032662401141647698606942153568612491843297999361842897373874401806154641792658921159943279399534733725259814647783260933302176932131658689385665373154049622089939372019434286157560224039411448837136505034927989366522710021153719980343795710042927122767026495242503657896196670066717972104625544309645084731884713865234215867942747657523578013651742852698042314725323189679871436404777096498435032674077315852146940872069443313849665885531498933097385559642373774976314965179405324317504249834498087014843161081608356219798615170216561864989958963472967819712719859515343373800667045659979892769079383498960505983803464886695103689977821860856932245513112805487091557613379789482134090673894164180324574233651691310904057187329489283732060326460909150520341055870947195396159589410794266608748318619902285011118512587718339493477193454023015007469543364031516511195412026980228982503103541637149656094604259926404836556828146580598358656009702834393078793807245646157352828176286422165428449181518544322541840708748953982802450321806519348196145016828318717272462887710040935653810419472414029392456158472417648684936381802356626010556135853322037128091843950501679043857855475931936963501301295996904758639519484672925551358966467727456665521979331405903016015785130106130911101695517204358045756154386786438631319916167730169115536782633036629993138537916831170453957940752927458095100022460864400331993668057869367850465655239552445099876364883453659865460197129027212524629242415050682184738152820981123035763090143597863357264162355074759645030578502688482962571308835193952099590463584039908227378961279217008230144260100888775920419149916166422406883502561429486223468720740721944443023850464033982401662413421248297231822327952992935313425420219406112027275409919536875469619758584753816070609952940853644088993547977320727318020293074663858613798298132377394904955216394479447307871463791670309227469187938987769408595451131604275098207655245217820893779459823504390303246530141651849151650275009735494351472344011435319545245054654662751173499945896110829603822270540599264716642847982289257233003516802649272431060054357676242677336351731296469330271487264956630913436670448136978081948941840919969957191537774464725583227934458613328136862991563637414655657177412282561242020267468766295348187614884285899781068691423182046772641807766591254722595325397496522768483872014326621993997134710402824921204735054357796306413024665645583892886624440596666732260800938555926173118444796342656497506690873029003252458739523276076381948531139923787273383865476455307003825518682428707097635663815202786333460817485251035172946342800191712402534038745304755516924192757471821481821238229411963435871766938933315623537472861250620247742836479893070286380094337399234765054826428)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [496667228191079988571499021167583155626801720864325753794979887664548136884248,30506011848043777960030401059264841,253903155390880393487528392232583797090,2308597880447749002584670241931798833797475,66696020751470984332238641286424865389959195665997090630244719,2236790343808484952585636736028818498077127174012430644901470713667598561594608909181896628592,30830530399284353119635293014464881,32845106246875499990849481831414776173947267235477586302964604394653494863431246027122,4912451969686127687807693789556,1211826587187524162697446686187568172893272749669521344542269840019170529252709927100128088221903718979958,30506011848043777960028193713592697,50358525201292938452779289731389173464321858068466417229392456507494504846,219332924006678525850086970036200774040,36348583872420101312393860131854746,150118138481178561977966641772332044622345773751297320101430937911713202019947315500782563067268700571,15421014317207069314949052134456486155566233953326095813388052693082342329468291376878450472393133,40242806535669791468611287131789744,29856905399157844138796057965861298,3468431744833534572395951060693196332061954737237161623230802037863703546617403828,271180036954583449817358817478283368886,2439304196318859242107892850015081471154615,32454083870705731396463146419362238,99061635519,245256683492843125474923215834355014080,1229744545124946596381906224426687199750901691365604895741087110966393094815183314276313558715768776169921,43243523518530599723453031593023938,2964504570374280026819149768223273392993382527858757453142263445953423606784727492,3379503418974140435725655093485853727385030283596278835288056237730701415126669765,3379503418974140435725655093485853727385030283596116576011227024367309837116381638,4991683760158784831759117425096,297767842471780715985055144992405723603,42269215117469833962630544577698260,40891873363220617767818100490344917,32845106246875499990849481831414761205612783817053396992859779090642430021683589159382,138253991913213185178547718289151760856,1030865046122211322512475293504058557535531765066062141529322478979019682074327238693652535769,124841793360045710254040085895398248514243866522263342522608115375045069331444197400615386,1022709442064725914216718702028279952795478286614950245092391965461005567423455975221374327259,1022709442064725914217381269677571846919072023177728839535827271922333924532751577546859059676,15239476727616468564625999342515847944468687170798279455846019195548619006006161152477,124842461189535404422232032002020282266446496606167362631896974920858325071894205727611358,131250263417315622727215424783659305921987385489096638392356582165307210920362490092976670164065032671,124841793360045709591378076790169097681225969190864330379943924041209068032158009280010720,125838018288398208517044789996082747471136724413014527385826244267752604531077532335839713,1022708944741489504431291254003066945201226703190560204224305920176130662297667566951387470306,1022709442064725914217270841736023197898473064526304541799507947322330741094373692761396320739,1075146109114205058638632488855441181200235588440302410401380095818235467174128761171405827141296701151716,38944762012252443301271327436413413,434248607576815776235692980963832457002732980929226915694570146523535465781734,124842461189541737575107788572000652997381450425745606282978031101079348015967437559273960,16458891953818143569227199245614054489710500335,6052921097436334168211500983068626624276784765927389570040526519146994,103857689066296004630471642159455221472124500695698817558059507,15239476722188051733087797759116517665369687819578577494241459716274230230818826066421,120541452790,446097317110909466358946296,19472896006714202263328637526120954,124841793360045710253864836369034425428342277994382619579126444039883361808837843842341372,124841793360045708155599134043714819313215109669974527045604869537701168268122169966434814,8378023527178376749053943003910017592680744757510378863782262240364128074346035379033590355565055]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3979282301388116828976609532091168018985134831015874870002235984014960954021423403853555529887808815618420682739447401077796459544649162846892713250805158046563064285610080033708833976788193966871323894489503604914861831561767249899181221120046802610555480565935218958392926681634348702426059861526926985482154621785774291865276030058204471756798411794214183729852936410822686285258493293533712843395712994924703953219712980425723572866637785750001798692160756281230851200656801104371803852529132391843460060771732442962568194141311304702692577690969171524105858617295753341132552735246760314206659989812482080279120157974966655402488731045961337108907930117309633467124059154489833309270874529586064041390266763229927146136355174662714955628775742841220169958033855955833891008730529626908066463616140059514615794039949864703618874034665124480013264264352824765881623884178412266369216478681993423041188639676239697461777093895516035946198608921110115033181814126674514034294144125135335347289443312498309348507929686367423192849066541535997426661312586176722229608186507884538770368639988216882398613112824921134963198187522257411670126723245006528582161315560371701237714833950751798212866284404082995948125610899284105534759026891148176229110065415021694392308739359798230333813131892980483827234778192772095632490280719522837970071664795428929692195417341380299375971071841595634333427562378382590756989876587299704801922685525715874591968153666971288878740849514165709082163553137831415776342079251159973744551034177011151659223987695960105940384575439998924553068523164674145159655195562073440105172441358423597231771490305318523802234652491465811968695147366582533193091826927779392949944145614985138657204653146863125003877373875264732579620735869868658145117520014769761841793458831757038455443749796776675488976314171711244831380442105531098280344394329310866766767099015001224948925648454486419161977155556319202565955266689287572163129761040391391241965454312850637654206119615354732256545127951494682869076933654310264463496764442084622784600651191773304212834324456704046278373888030310680563015698211410247907935899793879907680657920856065215554660612432604432570889757424361381926549584923757763079410776404599400728674356627114170472372815787581142084823430639036576119648393891338044703161062879187539110697986141750026717136040149580278299145659061325977270395695187350970988981547155437980716241531717043647155688139549257289164072570921411994991988311950066680706272105862409523145585567976534860665467505635146045067198194957706186858515553039609674650063146042439276381772680114003660481582761965631733450729369505998868231730993855238075880797154312560893962285105808165284421799748888848418259773077385619149195397150851112743652138594393750693895647823103277830447285569594706678521610882197798278170902177062079722584464135549301723167666920419377490621570573826843713948862026857991917560090357067903791515010207002224597318195464384835635259622134708363806317552555463582703208685279107842796884283506171113835283954066626271484514259174876)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [29938936276056856999527197572897285,319035490404372015081148739201848809990,252567355884477956602740941975022901768,1269208222119133182712652646462102258625907199952820747,30506011848043777960028201499138574,24989711411647997950219589423766033,29856945022911246256150563133102611,15421014317206280083478599120511988374707755483209387900990537804599042951952521069785712493337109,8367245190499848759971099472133002056453764664920626118994946767365695222223764663261308032554449961316620823,13069553010992042246355860416995210182237063697913593567771,103857689066296004630471642159455221475751278154542705082178076,30506011845625926320794537317669405,200727545178486507209590395297667258911,27259933188061780012963484009488043691633355341633340111997829644828612205384507333160,3564770761753846323716179921424751293734834250571957893713690701639882599329700393,287035379276939263569105715424640269547233356097955733290154789580715088614838941938530421461893451305054189291846577925820357172,2308629782568823608051042648757317378775606,2308629783948037376709519607059730924837431,30506011848043777653779020200581688,124841914813915799088968368609191648240639455948149356055365220664971643053356739746437690,279013575154500017689493780681935875235477727163705958622601767135462288880829105075132994,28272936891563133597315378818712111364622909230479162252873136791763556932,3723877190198438932060203424327,27684892008236158341614903415146292250391117508177663112214108758487825759355912067659,18323786499961828551177092093513273605559533762564795469544366373004248446018838520954007904852577,281815159430835933474880638420690147943,18824324472458768444223765541558888,198774839040538521262847820946224116212067358317163,15239476722188051733081214937320130997090513284932367711902607723958599716149263440493,2285679207665664144912333051331609148790543043276814806037248830258890882568822578387266837105,28272936880041187369582625372286345707005297612741855482744365881142549109,3763604910482614933174003079798,135891329333267851487415510936561911421273951395037050463327683390778533137505293363266485837050780292,16414829489969284058152785928357830932761713294,142244596290228108517109169756889848468,12683653482054856281501714905189028237667792585809210957164033792448273248175255386911213026089621,4068697933341327284480278882588115093317990526322132596129221717084156888624667287,1229731421620569375329871449111714337661178971433880927941340858838496970803414468800892187032542608366234,252571250107121857723318209270058228379,252571250107121857723408281260726327967,384493641742457898435236067801241788028064110463395827556679378455387635456728,53008863229591769412856637450985683260383104790413137333796239096151284604,573443286566003729096849474753380524359068809916620934831847899774463079035507220704130532981386449624014,8378035749394416903421139455243081446413700340812929419365388722784692519760376541669978854759375,370019630587793374007289694675155799546405362380190757051747180454398494251985,4697647407376625046655502488081419438013599525838695718519027608135875696819013166904399684177856000407903202,3723877190198438969452727540707,281812644075325389539402783025867791354,324957268792692031369203071914146259140335260366026245242946504025290189369199622636972075577922048525165167544973100337913699327]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 59079964528148366505717476306188719213825045510636183032821633270584409292940565771100225663457646074942674645114564175622854093239643152772068321627848223401063668587338148917371784285252433553349293236065948192144244195462429780238674046383488641380597795011039956810231462988070481414325636197339715861060153872195295991025153746842721003855190945526080836321850040826738307547376495167872412230774685706460531725375340320435198376729786019337366854659858155765821700760324259122122897177597349267205576180668730122033614422329469439852669273900313070084137644625446632214495628536588771968820296489164248070728061263547560180797724791073265569002732023285881930571026029615043976128395024713842667791660046470798711402368521969266148632802440589288847854330673411520139137673387208703358354036837169951766029355227812360436256655173488520074329605476813391282837417200383454051523188894811411886156685333226878084895780341706266715211079042627737458148202843009186641774587501326726085007462597769890879812334208996417967521626918622698855696151744899993544834541546826838465321142950124115567748971130447270087962365084598488932583135160887011280992046232277390846329932322627591521949906713255397565971076040656693386641937795748751289194165561970254912834281101258718289700138287843648904817550317013947900363940444463109492600523090621154519849717135297908649919185528150699166226389647371700992388878145842972661954770495020681054738188220397342117480012794398018520338557417637794383135042255284721094811814389647342839196006671304249487741066125664990965731714159484547025125368748103757550169566662838726940286328888052444319318323781173021539266865261245189896358338043631988022654581408365662244757076931810128431927714099483709300516245735944395445235550432941153967596359278554535253225112806362018727596115010962566655650235897594761718415192290866998452947835419358218111947941632100257690687947932393242472213397820066398664708040016397515154419715716556686516442390939483257302869449929343900563585864129388775362484314327298800569742716154442936005522231407841425456880389137007583267716070161041931087394210664839558790512588711245191744880387221110513509887104924272287394112292822655686030061188229185553110605335045995240025395034347571930277903361667825650187475982521794259740512575997410572016430601304619431558517233996374835388965128553015858743391722850146955767728141631116420625756370185551979267802339051344682339064142213137089248332176142624671932821825965868098383475960710481367680236297709436023603171418461893163635311467320495186515972988222967985037370707172582864956117412959116093645781714449852252163973171051287564260419156880229358816626558903247802747682230385701311246256285591445737280652130092750169161699130539168619814179777192962731175911546669134443158153659480314391860589087811173000003789793181990134801022933115168451221341145514055199826201637983939297295155754435425317447170713818035384321777423500028497638173870995544733928618)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [10986197222862293321027284874193653306368366917101888478218,29856964834787577560138378168933419,2221506863381014466588960054337308170394774,3327628563768885790633178934467483750294439739935670169679332050798259231698197660,38944454997077333360948881503820962,1075202157914678105853260581864246909638699489706224415693120937363294801958203318523874787082282169638054,297762730888598233683299537699821558957,134470283181828375572433781619954354900143692094686,737271219401071418402940291375506037117893466163354700388582038767,15239528607900201227058530333519837324672931376055188430136992275743483425160229559629,3327628562995822755488706544126958458451337321976726018560881569591676509827112271,16714488300617575247801397398773073,17201523622633386697143679191653715,591067824264611936881348224156450712359803121926701828171499967347635188312453245831211546782977971913487786166033762,1094476377367847921517407706992654092082531,53008795786941380615778697143044990865165546672859631215068073027312033124,297762730928215942750962290320453148006,1882448036768441078484881220288833055112047523547469563438984355259980002427565584783032720751,69453588510943373620183293551583593449208686818216632131202953905427296248189161276960198930271935859,72302140717329758962575464625517777657046711069582593711019921348764093211553134074358785843150548216838279503274,2308609180265115122007133379377779398942123,53119291171141824798429584653537443950344575374509358620329085248759668142,20122190605559227364356644617625008,2341280274930123644332304671070783234547121,1341090721103003187315510008689380376747908491606662580,573443287033279424640564275975320107376206149825738886211280947252567046276354017010858232082019173637557,18824324433768419273541641257098678,15239476717662935409494357204797759892393288443374924414408927727474260240223424323000,281815159173334733749390673818695245243,42269215117471162128203851665415612,2204283806685806284571360881985750317477178269837362559011743352717583178858939245994999815614,54775710294374975243202549959085351002506820515275505298754346384018906559,2439314162932580145161355846382709584076224,1897364675963376199016011474403577499194848365597942526165435562200616879116262850,37930559479656249826756,297767274564311812705121484557294509509,37930559479656249564615,4753999269073784573876480515540,10986197205322132572835676400629488671278900958569226837462,10985682385524777626372701031048972672648786575432227233241,103857689066296004630471642159455290829407697806589199626083806,45191149905757299415808976963673567,18324967990277243933720000914840706793336580359515351137756075888020376281089494258513411237486048,4753961791930582589602947571169,16714686371023860908689361723760098,405300032777247014083628971159366611831195995625747906756302188488818345385443,8220468003505497945733857823352871839450691746700653071524892198690600922822896471586888351356043532930489852,3773490297204823718706817834494,2545508194359081508013948542463]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 256907176086642971660547812189066212829707471118289818116999002158600600490982674278549983031613218492103484499797438088725948168625339829825832606639367593445604691562708063578232899576031968312069316292651998531496174016340532859611048998530076493627642901600311142631811800640294733219350604203244531013241272147961080972143899520453658724792144260878558495996763899245190262763410415390240554371758056579832191586955962552340579008318080356644763097858828871552423671212127676359730119550707251253985784260609382249605477424855448205122492283163134571136325423635991329612411477700104747809676875740504281340530329670443230797799812935413685024827227844148459026224017237424418106497445776895118257271202004070269798786882131351649448226153343906547416381363151943064600093524858547757026462316550681193859349579500244353303283676800214946064082709255053913619344950054654346074935053498552482596809563797246775823253364310562776569688864219767318648277841833178554142745161927025647305861967893927497295892458802353748210506056853545978183107664108123165903501554966037997354705076088084592078344781470274307607191619597758396858413413440703004480348310180821938621875267480858634356059490036063225066103027375723586730591814352039624518492100041217103310478826297826659129336690390307704017028948060345593010274509436696557828444588577344322513787092219887777920514956810361843758276177462912381151595114287929051282582846372026961194394815703037833744135358881404491835786840829891785106961803717293075324495712940300904885294363757292523789848125631560308693030742363861695594235420311040505850896841983239712545585827828423652538005654625428544155833540108283654642016337230044303336407091242247792502110692523519026251017877062051222485429438444234742878125272647355177934300602806652404445408952802349766969184486220050153745038735369551963624103329627177948339772837322467597909161102480709717154818425774342487143001021381408179281907920987389590005631216022175385294491665005107616503420088675759581382893872333397010016224715157696214839100355962138682854444253635993839367020528135008497811811011780000610147991360257710638061126888627019564247333034231693791607102396604977102187754374129323289598752675907268764665818639128782627810366890890531725835092439554584636388831231590725192119690599313918713673759078595813919085490408205283788965864065008649920479057243389344798773546881293945034594681054342395364059857824060977455873676078537017488561891962639311111568831694090597834626740064279247060102287358875247471054564480823267722096452375402292986906953262790667143234081113625697613675606268753742352465890362125043950134499767811612621649449697254035549465018303916867466180346066212635578719774267557540819456671832148947093493191081262093673925819852883206786147735751392737777697351655985473504916052727252665560719714787602716313653295693918728024271276541757070051199925721835053654376214799285338025615545925555912545709892380448178348750290090054913944)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [170161630466852544761167226254355078667,1341088526397160310835069669588679547165597692532629011,27806308818523615979458883156708747721130584724431370181703457851364331713127551082014,27098557114181036624049580313976352,8807599169709405098614070290039764667386184652833590537530268640831757903012867308677670460627364717522951733,16714428879495689549535008101277239,2236934569125640128627929799174890965983469282167401261933114326736551342070315451439075565149,122767824919375177978255396609228302022101878704373023728938605546183900416815993191438933455964053114,271180037053621070811828468729099591294,8478221253777267287620030951121044122217857277614334976953485584158605496627938732992251700551309,495762823700315351875127597032881170989746863459245422149576683292357624602254,2236876382307032080157792682587458733223238951901060884311617948133947442798456641122813091472,297762730938118252958780045181438664338,412537038448991752407916881529034878831180454459352509840988780118555648859797,343615741612568160409747186292697931414,273045696265684198313676359378517883066055563233939286378227637407918188131035760976731799,167499441442216961070835467190312410777,18725119263396862848231129711610299645366146120784843707142187320313637500511803840147011239419546,29938094473203659080596152629403293,29202602073954135352241632731534229718107494685351874110366617546073705080225486610084,23366871025121762678820335533170345,53008795786940978562508559895371222835441665737052232535169986384773783211,3383843589448307156827538160956282656514579408874434742497836419784364,29938936276057447385418354583805615,27720446653495945639604331108567999008764389076551771534788882002934505142,253903155390880393044392170314366688954,2086163570341792503872506258301008648894467074736918889010084112381115671307204030488439430849,124841914813904942144877353947581131316412250222142627750151011466322585598448514401148623,370019630587753881295067007868747292889568734100352258291428947009719925743318,8478221264221176906173513302474572027143648687448414577736507166092287057516530829626259124887256,150115300918572582687634171406748268157288929830231414308840405924742363238161291158438901671808736986,33103031854804450847416890883317479,1034939117892732830432810136795280295298569681520502964804284328646048348668178743774578581293,18418567331989838239479334831398704,348932491296809660466281005539713425202,273045696317582577983629193702165303535144502849168257051640667897115318539321406781660998,674823090807385045380789953512110520917336132331911055972262976979594250229757521237457833458117799449532080909819738,568963797081648120675127491342035673172573308288927480190870142509627628060235666661566563733528660516749,16714607142861346644334175993765777,568963797081648120675127491343845366386512355107105731834674137147542451136159097069584908809617067319188,227085899187653196224308901662893801542534434772918513280878415999239330209687,434248276292991129685661573662522146385258387013740106828159321741683483484056,434261085934210772972051022634195067459312210676032041383594892085115179245466,38182514079275920626242718999133849468658695529269626346892677345205389011795037849004557460905063244867060211648,324952723548728586097685056282813185133136879174340343797555931740259030315917426180123347286717263461879270912448112184757690319,140914881526516225318308131789267148753,44866631352098872689025820943097810,2308629782487594929596852078492262933471187,324961730436303354587734786770311087817748460403337941563040190218483272538782385355724319876774720323979763134553094281494634472,245263174269982397153456799217038073835,10190158653039083046332168081583511712426477885767580558698130774501577269997893791625790832774978466600141356811376419915501645780655106143897624575]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4767001959106448654662407619287416822346375175756895528839247223081243375109596530341005062542543018046047858133084653241306801290953216412301089737888122459990846326404935985208174159748328997997008996687527056200628311768680730283671976579985066871438536928610610637137312410886808613900198994822738223252029934913511384282103863320866760900784234029289575213004417740963373270164488556354183748198044832335341733883875624011139525838015115265700465812587043628861216945180750752549480713106104196575147702287132069935521083270025984178278193063601800795858240091452293350249707131033313114879167478919110888144849286093794642738480016426703993824542387310969398031883711212127617071264231400513781589885365548194710737768586965973334669873177214688727941927168696754177809965368922426719337120576419313531411409408967509550661602213281470494938896533812927611218694933287958670445815666097227032735412399168058859658359552481900211246297521657634233137076591688248150526608398475066720258342159483477651376905845537699349436696360348075790909719709905415799829581451081846381746793263607747778319512826276037082168181094051668503774317932724442256527157737405764058164792849523628606981760939245238690076585313755781704225701233775323818468815575866468526484226951389846771252497096897668615789592762989908801121446811548192429075215168850414374377330862920716607185661512746161923038886196042416816166522472882112058457722832559700800011003866483335479362765455851197312066892885011718172274169270933514316095468306891710126875046129381184812416205917741573591869124967312118151812524764857893840799750697132254009023041257613358956552854924292720940511991372787989075231208402364354010755747929607253062866797370466465952318927117205815824742357560164754766915796998791195639021736386716282342414681191584921098966576848433808565619906042486925333923074337268531053539929838563930506471707846846977731804388008398979585422456393214253891867159218978011550221907044421863649975616514522392240645715008828076119776970747831627896316440608389230546997296605151869398952036988142648125263379058260392195672482021380604989088732346107896888662320622748681972593513508152489689990030495730762075945302712705574891416729223360749562385526955697912417265028503185586778442463844288825398389905901612362816403947774584723930718992143459047353041274438532004593213393893857050997045037849927687150452554029606486182619320526443806235242724909035536736691904715862300418444164250221683712987951139589578982542426964601943196607461781455388280086938041705496275005153156016763589687452676599822836165838337388351215219434515354007684392329928006870124270579902157795805714064534638634548745216690181449800965689482851432879953816850383606971776071123482255846686703459372394113967401748246012459688026584788995894325054549417072177966740385180738059736273903358430020595945748468725929454129242104562483668556213247795066344327375691000016126287553344904097474711039167337768024655184770909748684991912717)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [69453588510943374105850523845463339000450460554099512328441524351981868936419807978883165986224185561,16714607144068501486533702535618783,8377990926147106748195903924314206683439991203557057390350781776648364277181624238281114730635515,25802931512559109248973026116776482462982816423043592706854842072280040260571717443838,124841793367454592615393037484867521511929224429672196599056729340986573957523836675301635,348932653486757012514218377358037033221,562239368134643354359106464325828288723315684614804833012114262605748780749233876864397694199686582345993,308704215701568436178661538123001317819413887752509189270232056749914670388164500585575606722965745321938672223451709641344688400,227085899187653196224456021234816926872936836087524942962505814968163095552367,4842031312869344840761991579264793868084425704670907479126884730955761968925304570778784950618874172196253832885724881274,131243521708234492729697039207697908857369251736423762146235326495390999596582488042587462479921652198,8807596922855797692091129632650338928635256188293363468066436247014363733990500221646463317375848205726622191,324942972791601090436685677460333881006224721195942494684404036771062891100226528921936882661762448885180371096060585536617816566,16054308431889029901862870399999545430582204832357081124205873614874218679820880404352782162829821,69453588510943374105850516608015861179074163524096358792786021683767656081761383779611230847421751807]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 17256977613433408803181537489639590269089289249958596282599534158483344710529117909208186178310414776449423646943392577157099912273867972995637282513486890065795415722280647346170912837151946113854373985322130427876395664475092666533362042574287483873559114746592873514418392137181630225579259698655987352230348087483312356326019423278341359208486672772069802181405744376281940089191948571557127267803985434542489542307996060469885643201731614411642712942597790385235676283508858968125168589327654075231415373131539127641386655664952343610192467920987247426570051710600233140511780876190856371074866066938853555943123694515642731024552559656697775631437386663331746407410848992968558150874573248532520337998063016732423206249526490528504810547975367861930932969822396879674945940036156469206973444241199248345724952911271435875647478286191759155354697044499754571596527579007444967346420799443325839319840971538691852542304460739856479665519608547085489109163038461856535179412387263632512134016001457206784343588389667234608710056209075480098431498606269981363126763256528058317409228013473364685843429376943598476396987769923466102308790736515828388832210894406946321340915983597810112007119543227514929528573086950946410388088870132947916959534778919496106910832185292478657328946912191693190076708671784321569449205688170402538647562825505984632846649264521919302447904995401253084355588160033608373001119299605506240344632856793354151051068314415134601896595419302324444529157844712038699920912366802143599481846896372989340428220443197759657428555177428116132884747374296228875816450139077735628812176716650018206922007789767242223901628761509500779624231109035184984204489945644619178007141191530497095882237199718249500144727730593638375426361205241685223156330658279873909676561063133596100256810246636639973329999931219967261478981128203811418766686789071013183765568876494002627970657776748822375982848703306909187414457138350971268722170314575439223903749390800603970026879782033420525591584764590471051245045324876208997412390722572892314455382747833308735397088023574633095844384812813710825631450963704541947304277343714934337918770436056280342473080121908610427920115432099910163236908465607270895177625685046488304192259263600352147975171297956317217548095223964669151382506553686970386738612877893668763089831546959653955496677875590874346101169237870375609952375182376449349964608227304412438532007698789628929028399857999575624542418347530262711937553254423583374734637968826756508174146455488358178755106522045874627545551496919000686449978530314977166412008775636745895639834808655166226388870020931935565647092693114877165654045158784590527993845434998414798985607318274912425510202551407819575303584411369373889855963451957641442816281694016920027574846916859348918414411610496192093864)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [33103031852386599208192030580417114,33207039987304958009949,154929522197328192671613944101816335402403345212173,281815158995067740428888890052562920271,15578613941691196005921510479274907,1034939117892732830432810136795280295298569681520503013804945165261187087394122213949201032163,2661934865112161760950831420128531375796707309056073447047313258277195634274999706761824083061165935037352068136108113183766571230207]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 16244389918216482582041578078472598592972964891403458552142525888623520777375554394780634696036816602892619914900664038079224291979719505728613804646450363139748378122968071743553630398367802630412924572412257801074986097169745145181275548308544430636698322333377551320633361491622732682112054133818151570937492333430643272873896857320064833210686573011961950405237205972414103519443152665954700211406475177958882669599337740104553406774230038398155494547483717094000607852570028343207231174352839044118796060309415132615148746819815946232254380236093376902085190993669158262609346036623156358198818618141692590885715888797118845700657001274918781818244854446825888194089758665914140598363631064914461320615718195322412952604532531932673254803689686843041729295514288205847892562886944090035042389474524787572448245235248886142615486996902217951235652339937636269519278463074588156685447047175026240869321352098109893762006071509611537166763782610356235152780237307117269773267246155355221779148190425295385477857083372295934854630583371658142328311900764054506361400578158833860355102313406383274413561636687827279300898328661860583507507155473602811367517885016106366716549258964378106736719713336290613686717873455174885877557368070784386241468459161270819887484862209973624267664378520023368319098602742687598396310469615732020190436698307931026419342829630085246695971732532534600918303326026483662946277824784533863086126538608087609427678005415058618545117292883177048662364299440664839884246832085724166170401172859327742808069616950661469205095807221174720962044364726722562742868377738962787667118646994557040375462336481755187449935926555590771468560877483181762386635988277650567515479632112757752445076676233877893433903276978090564090421144400227051146307595510142906501090513734544423498729628314978341262813876112720866353620168906280529992528264255804803255585477517788401199515126546839745515065505069134374876121862346164051606522732337699005289123356247788795260931056226243425842126730451181171772894748435833376115892480302389792970674045788386865696232337821855585912577163581586647073600980262583345740633131367716513712434065041286886352195073574974562628871863869750583121477173166502667803761596436644851871558967143142943112729692600814682801846798897670354347538391005811843372459265440363323329395437275091414555567542029960526701816544393951033703846076593911283531797932341135562596190496398945405899815240197570953304784419791796634400303875302376684276540053781793880780825721621478538576283799282994190011571475424730395271485996457410969089990045143332737730834976466925964637815420365457969382829499393356080440366722565205708584179011846014095870053812206919798554248340211696141631074461279396987279730082406640992973696013888564057117769773250173514478839469536399537337223251956)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [19472896063534011311538107340727414,140914882041501700103051437748045522044,297767842154860811782640174700135720061,126335341539640238089942643651767614172188681826233263428987495427431228573998882830263559,304683694895105715256173832,115709617420,7339757808621884897759226112836619806933259082611801493639708695354488600150319577895784165919796380469568786,20121873692909170307006286280434964,6052921093618826416224714077625256095633199155116904534434444756657432,1496748683559338275923789573420080080966150396565923100,36348465030176330060011453984810271,2009142084206316353665429595411869469877537,3644649027684030463883810874658,30830530399284352705286530546443557,4753961791635416667837070058790,281815159173333524528423154010167715112,2236790344233636478841890354809784072925307801828832336021981459474385731374502497438865302826,269077613120825962472089951414075122897399484379614346190622993999026281682594362526278955,269077613120810583835238120358879274070777332840832172521078082699396110263228487171319085,6484280240293236652939386319017570186411393465877553694132102520644911,5513722160275813620331373775884863482160456266666093084812372551673136,2060145019191591904061881328945,2060145019929749903983484871986,816220684218640490196225309020154740851576416276657961785898575155,273045696317582577983534817433784580484159477475563194103259144573710797132195531249165620,1211826592961441530020188036423034007298820862551190783982484319225177455252500734173659545246294613435701,350926333013140101358080030046031258934,2535573241235889011043306939704,42269690552945876025454252550169913,271180037271498519054347108591663326523,2874788522477691342063081152862347763983677,26936109643867417779956117622105407,271180767438244250514482370692709623104,88065510073558098287883355356032393704293524579673,44217762628805878349397486129554778,25802931512559109248973027723812633376813654477347092616807905086315396848910389224797,3733917319425180065768449549663,3891085565455005854683798071882120860571209884847302436289195473341350173095339363,3288214185357366171002347070821,18824324424095979590810715439768936,30830500683886525986080696978285929,1069699889406013868998261843310,180781498580257865092398186884493485423,343615579006593158382684746884321715568,297766625527204496884811687158528091507,20447045878908191852312442534667637,18057427759217425311282081462839940199235792901939978807840351103997086851652574038482463706850679,297767842471780715837319056215852983673,4753995642296361760984998618490,42269690548109729736927379731916156,154206026214182859140728755763786556797,370205900027974678770231356408006354302,271180037271510610378452472757127751039,2911754666534079754208972744064,32291636445128713828308099138692481,33103002166009043196203233568368004,33573607081459596104445311600140824691039460114132542932737474733505714497282454594950,297762730957922875883280833118063306120,42269215117471162038131859118007689,297762730957931338363946062532938048907,3288099321908715335158465963406,3288235946022119232128468526480,68633302800673910571313540075774352073075266788528573544048041846417408110669165514284093578797131155,272033990181696795770824084,546329209269126762632302446688593689638892361587204096438724306328,7185372117009398029274453119819309335642628121213823821926423788103066,6147526108626500119588033140496078706374490572538022899691370819626396,220665883638958728981813157163832845726,3307908780684068553995091125663,2177945404801116462586411520497713007830434,30830530399282434243902862874027428,1227511368709876026808987920990097542404779010615395491506004435291712458517718860689222019500494485202345,4753999269073784576075235337642,38944454995868555241400827590485420,297767842471780714951893355078451471789,163707095638139604796024345890849458317892827489715,22068687851214777970012095779481013,11196280923505158480281030138191615157501699512,10986215169369909277160075917012649759386859954072221820345,8377990931119914094178999137624826096882301283201849666067272118470974315174221870438416175605178,27586176753566502289896292148356541,271180767448148981820602349378037622206,167501876292100340451076643500984903103,754362117600910286976010600854432734983481694090438096,3308016377443467717804030371281,1034939616672985752487188203836925731242689763139691493867359376180139998091380189290383386066,265863855068857623359001335084450588117,265863855385767855564563582384811288022,281811183622982011441178835392545433047,40891873363218994328236625460176344,4912455596463658589289255052762,67345193376563314239096090692800351821400569517793976068537279718332586161583845051276029563376480317024321938919,227993396132590132987907388511200766305686414641973675012638200924607394096637,1341088528671781869924148543018056612388074843213669887]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1560038306086567147167563916070725516822378491416729017211288443705601364573957645445668994763132361219473818448226031419697230618794660727319513639671782521683122135711646356632562111066513043968142115826032511621926962010842205731656581299529034142749007624990688755647043701194978014497952987634510347634670662094145365960380484630950833488215303335691835659444674475619855081480521376666353908298780536022562536743562158700816416560304625974729765770351733060640968578512534905848741122004869227284144034164411731535358768493477015136569467797693236468826697328456582228902045639705519166965714430515080561737152916321603798733562409513129974340124997943566501629225363872915567639451236918573178408620102166411370432750188654251210218830222129509293637379704421281778633269945579538023686744441666577661800640672546551377933979819386758986565619996170080913352738882275146527268195157609220052076437150240523692616582224755668524893766465398096859717082778516044520283487853442109755877256432429992842525359465598285669369025507713001642646302924050899420875760466858862448942699145739289212212021493564639495864936425150355260101099064568091568362669545867305984554817020345789712408623155621187807936615551314527643072492149712129006837434946787462833252930072808923923525825687893321118520964224213737068596492216024232266973982778370337108183676758115793425219960341043666870480307404421303808779287857996304955928720227169568240083250631510327964908098089937017018115200380242569871404782922686589951446418650988790129907509948106468711473590985889301117654375175277647665120707398597701496866989993948269505587857943129425779491544112208552846632032972783432883712587369647880545800707071309863907156113669834142627080161635117947343353026852296739888973162430232609862994651518119509039229565358993690689013336798110957714076210390568795670463631581951466572358570769545416732650769214241866213939093574390476379593480827247245353845242772612044241916600319451546217645057321186828645635442472406592641304099779377573589052141112895740287777806833796172181442258465789941653961556546458146536331604179996582523093886359123233097478777733045764405207482338618845540811520536998755287633994094069999351255289674460837765430947644146830817382728880155462444633108502807087114411646723019006717328777469673921876937415517991189105074441165558056578897769181989971535609834852362633489491526519525910865067748060099973006254190910889541431535548418524496659082022107771034973368245562807571597439194400150163886096502994559811407627402407170826991058271576970289321865346766244028843775758920759830572524954564352420410243594233825764386933513263380786945581310274631052610755195934674011204764486275907054427059732647453368140897779322386131055045214909648244964706323217631900404964431434982567225197940388959471658724060331175284118438157538334402042109173095951235950686543039973269567677043008651202723066336449283637902685688696406354107654716038789001497376874457521676810991673727980639300888451617888561542264046899992034149735713604934356664575910617035363358627950039175798546662714741867239900392643179541399335120765984874278325899199460839922071939591719459250423240640051432697092421508334512209761703858060)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2308601204166844907717575776044281308128772,297767842709465203527704007399515891222,13732668690003615902810059699139143446690659744077180904985,244591987919674398055284643813293205020,14953636856898836313488863212839495720488635233950360346320701086020831199454643663914764734047776,10397647096151864660438307345725550454873405282600262051362,281816538773337057115110561200664225320,69453588510943373620183293551583593449208686818216632131827500000879355788005999534782303412724803199,126335402425901581114158716288687223052086152727013121809980352976359278176478566975383205,9101552230019688428834180637509393341325406188369301112144973978264929898089000111157860823221578520144914088,33207904660844987033258,12776430332364314321159258742718884261925270508752117769899,8478221260242591014903362900839371254250066757985683250045749024962990914091990595495992169178846,44284988404590273012962965221677364167345507893194741694108897682862122720,1104584681838015385253197355784053587299116856308246241,29202602073954025086061409991709301800805512629738822764789249570428279749195829356264,41945241321511058780127383565477610,36997254528934768401858205558515435,13560215024860265596188939523917749492646130808865761535728,1629753623285944788368496744207629004121707478733200864117629003857320664784251438560052782836,180786690887019920381739585985157637877,3268310416200443119517873317623,121319355060043456867103957465123348651404796471032,2177973983284185192088931761632634967271161,2177973983284185192088931905767614252427002,2177973983284353555562970637712553850808059,40891873363220765341770686139246336,42269740065711301152138375696885505,2308629783947948232936842063320129469687554,1256606171275978238866414743114402339534409034751385989572744844209518016701483197573099893055150916904710,163707095676267180627118872789222260034974231308040,562239368134643356845722646376570861457312795035080372798148068112597373164190065457972400110270292436745,3644641772357612848886253528843,1034939117892732823196467261918628141622143813964124961952397864777786311914457981388891203341,21419521989665897448954030291265295,149835152868890094086729906604697470496160112078191789345169443498431556883662395070219445784688043792,1034939118742739422631007098841843802501525320242806355571383632857381510236441049504566847249,126335341539640236102104889457919070262932550925213001022941085783578205965628364325758741,9101171472046419716939565430394243345260194201509771674582956445537688141141087622275695760105516056734443286,348932166708926524136348511668171515672,29856974723795764439373782738970394,610794830793287987546194025755314316662330869061743133007862589030319751656703340538863675332576026637621467305748256,4753990806593047253876044769059,9247959862959268649291576709356562246916512422518972359775337776065428214853374967548720323743593305755363111,15421802053943064100849452671958889532725360440308552409568248175491475340613178730280,297767842471780715394615212848554452777,40891843652659822492663888360482603,38944762046103104120243892710254380,38944762046103104066183100967593774,1366733511169865215805579845863872971941679,21696115886713367581569410883856090192613504910596813965338420,26936278030309866492907713909139254,877076629774086410166747934271788569830662515753605264844727101240,6770976878199772750386865984994753095241616779036894960508055233038791259745080636545139744476240541294634813,1047162827177465488579187602953682950229835294275746012292961909181259551670386669539224037196,2009122807885328968551752281799727373199275,122767925149700321522694307527927620174568851847388115746264667405929810564482127233448336258211358680,1829384642089908145706270747302884164073599162558899685490541912636417417274660877126334523354,20398996997961889827346989908475854380799483584387650548680439285490280132160523683163934651548374755287862671077132560132723925854562303]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 264545224082571773268685923905923128916190297785433855060437608897404657540096883560638222348259847436406953088962202823445784571201844453439557026811791811291939956914450560970870974614440777787700630085732536398189558577106706028418963840364879859373762462399574078800218085079144182793085084676864296517907215226839852027228052129758002891359057348072003270373822451231555830055447574330980650383533132704709123297736471665643686736462921275566869270686688541008029762083457781624312993600777093339641002530255748187988462403675069875015878600505021256446008979151586066300241906811036775432738081571114935792360980502726050753332508944304702385195974329090921622978499922429832279671350087572129456402529977607586840896054262294702349146007657296348379889361766789863195165072297011309601899495368373132343589332973166126057832439591599015117302517180483824674848878178223051641615481794415203217999630841989851249584035659314971804316567563972259011474928693429357642564783874927479588718524839400841717604690326278772201661001674046072204319612080231858016510974371060701758221063738786237071726527020774500756254111603969677514722228429567899056822901698247371515646941391078716253093652747325003130836606244658385096318131777959711518720455907375463759208737657487961564744362463653169347230072902746022068566395326094341333511886145574680504760439095441660854343338918507908327609232800325875992822314189345314198540145629167064537147688048150755206836837453774862708108456276862161248007439340566938768939189611339036092969976519156212290230502540857757571063896802306180422119697940661866471346997430081940199735422875129001014856077219901477706213117312915807767479678150489473231625998790750728747429364867866233106974921008016545004307911182779371415874985189707298771101554995474776560146569168234214638017639096175239008283424058409997910145644551735809269984565581391993911677342683323604203435395326160384962144961967610286922061363414244668459476252524631395677893125959648013903119155418346650684490987539957359237473390169101219930054921233863096724743965802966976063081576755851504014227475738668274235220520280764507056149152779047417135816759941089325380564685970079336540502805146448308982710511108855030655870829770154590559334459763702738520940103610588077810197160734147935173676983028450034545055591332219604815981649143034684855937499138705770260137615997232088723409114695734847498916389035263859601162913609492359956606024418218790730062004699268902259491028618301047615738333949981754753905354492296272459672787349503809271763426572762775313763764556333692595992495051244063144569031265315927637794655677506927220836057196921189356471358060379170747533522851239220017891112320001897057098251729594781206646201972939819634668992566448955164561412445232718263061685512825942389501209518366407704952475288480313783173522358232662574556873443897043227735722537212572166930709624707557570134718860223356257622011578265227052262616171133174725722958321086059474214851710286061949873338755418296859793397)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3308045404797508479761575782424,1034939117892732823195804559463018081325422030958781125116392283222486022537590177367217776681,69453588510943373620227766760549595022693188599759762585204128487009900182505352507882491946696026162,44542439653297771695887674085910588,5405882373607211061152705715536784959465907688975930794887958110677053,1034939117892732823195804559463018081325422030958781125116392283222486022537590177367217776703,8478221253777267287620030951121044122217857277614334977029724121201093235840576115085730396612672,895967350459632627597507721564160105411504064834567842926246207280426277547904983505693657458301401671745,109371014460404373486023891792500012867615242289349017163223031352831778305940562532526778556323309634,609280023460873688644637325468790726218686809990516211978710621457021374135999758584888854278977519462467,609280023460873688644637325468790726218686809990516211973594473696555272697381013328089213553983187167300,609280023460873688644637325468790726218686809990516211973594473696555272697381013328089303645769628231749,609280023460873688644637325468790726218686809990516211973594473696555272697381013328089213569379034310726,3763492480380742175149576857671,826535263452120697068709226683929821196486423222277216864009564250509185640475370286833971141719256836168,7339764534965310485278783255075835284161313551874940199504800091353947454318478775709880851624037090930567241,7339764534965310485278783255075835284161313551874940248556630020475405678491508230669386517920710400197896266,4991221952191477257376868970240333629183482347442308808487686293674539107900416425476759389927078962602813515,4991221952191477257376868970240333629183482347442308808487686293674539107900416425482805347262787408722241612,7339764534965310485266349749184534743098922479288817228699218552108151689762809219492853368876174485628233805,895967350459632627597447146562811772480872271072015669141933369357863155309627009661580534051823465637969,895967350459632627597507899429855872733939745730118407692048553242161938859603367307545614105172728981587,4991221952191477257376868970240333629183482347442308808487686293674539107900416425482805347262783009333553238,265865964756390814444975775839269267543,4991221952191477257376868970240333629183482347442308808487686293674539107900416425476760423016809083495884888,63737391290685703949376368038969877857326303557320897674765679596101876639164907682424616809577710218403540740189,1022703971083973888449584855667093029404577793359600789314852066736550012583924517938853587038,60127351070437190593925648338720740327825732106431028397879906083144593596104535951992011105284916549286524725343,270789515875589768483530598164951162657794443630953591068236746246218018892485440576242584377167511921475950626490197147601971300,1128899983360409920965105184128675805736554275777061950034772954394198848656901324859975221897896131831909,66690577303360200516638482261790904947753847081882024176363622,1111029324953575247660422441102220866861011497603674443185206645184224033119795319318594275066954363709543,1034939117892732837671803551881736357815704413175670627037545763641590797953061011625592596586,5516497791230301218431796684907,63737391290685703949376368038119900930522238034261107010373888209645545934343862315013849769039007784255772272749,57981693229898897628244728921087358913890461686660592986772483855114938479,1269244030291975666557410534948365508697319428109903985,7339764534965310485278783255075835284161313551874940199501806936000693765141997629172477903999781741082552435,1287211731689061386546633809990270787535718814485588094,42269779647145509667787327188379776,4600125158602274935590680640098158986097351502540337508472724850626158224551980914313105450204248106034475456363933837444,3564770760980621543708276781747592841946785236003564013837225130873191886501456007,24831597066445361276489414105723363021282649265475211949962289434380428553293248342154,45617703877840022672522918245973969808829563675961843126731158955517339408813877163535937448301842329587686875586381914155151,29208918073456638319475421128960145,7780443272788782220382857426580174027895799356316275042439917138895380828520737488515520997537288256112142482,109371014460404373486023891792720922685416420033094755347936523826892156638368011979295033461200496796,568963797081648124156390086921372982033333785878389743597205759197572240865223695163648089975184454428829,850776880684954195155832437297537120454300098240717866201170159783,1034939117892732823195804559463019286578022020907375508258016974282084434594253464520351656104,24345929843389481391118330410377469702881510163417042149895267051445745008172059601067,8478225339785099284375045765832095590340114539639986271883644629175543532276750807073292992751788,10147006840937158015490428030925589699696309098616916294956615675410287365474303034250180613006575581425412270,69453655358316969601894529225451511466288454901017040451290821103320599711115823191046719782854437039,573444107586028821276325444182494303676898888270725909280621915186815787228658682285177246804726463441072,568963797081648116696966610768725321343677269097030035386744273689479556083829227940988096717500344019121,70000501414310158847207697632309781007437182453726665093691711775425316858560526920821726807037421746,573444107586028821276325459007500339364344332896208087017130257436896778220931601158197431666685461506227,70000501414321100080062663615069845635853267682763426008709237619816312328261564498100326839569459380,8544983082801533062403282629264638007989836685962962780851258999784422328039717539138696248404150,573444107652876194872307118354747186670161031920088148034812317285158183764676273219926610270777277262007,949721771184803297921940570658262527100748795105912054469858469968195801118533131939168282980722560575673,115932833396582433828361886066682437393519937206921054550565320976835177462864920390216559508462872762,70000501414310158847207694918432689512776169575446809458859545596730245263503798385530666202475636923,8478221253777267287626364435442414640444493905116367255532943436929503481348652214223651108661437,8544983082801533062403282629345517847991165999714460845221609065244461292101321942902220829862078,8544983082801533062403282629345517847991288605346963826112317891805333761307339256582007079151807,7780120749545908685838247088041019499347790360036907990923127375962993139147662239763579903571583302472149184,8544983082801533062403283181512185537903542239922099823361373718567688679360804242065048593344706,8478221260739914251314054720979930525767871247228665803711467714060267763064234892095436319992003,70000501422470238631873427533427912187456580660819457792998738151755234716160466517359212745860425924,8478229413857901885846950969597047286468202732328016309764024436540013383788180030844992720316613,1034939118742665313881110128027315235189533297555026429249434723008363529330038578671949818054,8478221253777267287620031834625485973707774249577515997446344364186702720282752894954132367059143,64636589532065235913876109338896568218523156054464241274351006632769244463770762169415534171934955143476969318600,69453588510943373620212946278857289521133870112587790198602730806049605541381742387232020754744846537,7780116269235871491200123926107863833540111398414438526928167571801235059882060710269119253049294755264047306,69453588600573953168116509131102857864517286134448610663260870337575602781905508418948608903572728011,8544983082801533062403282629264638007989836685962962780851258999784422328039717539138696248404172,8478221253777267287624555183967201734889548689091605461711677201398191414267913972030216635263181,8478221260739914251314054720966434096584910408151027939818838850515035948504748361051473923123406,69453588510943373620235177455144301181025120953863225708943413724955217842250959315333964238652811471,70000501414310158847207694918322153726503534468017936687731200269821578093008184881548397033302370512,14151949052093922028697452717924303136007522136351289456580173272074836679673650060362474099681489,126335463134304463168326998711056950005210740168164012692987894135404496777358820967033042,8544983082801533062403282629345522785308650270452470116786450211999339655298478752646587981342931,8478221253777267287626364987609082330356624934059000271891290437130985930196099886026906373564628,529502640778130090335826133594492633389061502849503491410890809093980413094839218457610200619068375129623589371881685,573444107586028821276325436771800592488662381162182868724595812577536768627662583759891870298286166485206,573444107586118451855873340339176187398721525759979169059149934982401131836391801511084663962519262570711,70000501414310158847207692204445075706878537852438719421534128976247552879884041680661714321079904472,14151949052094225585554961427200104102789468951981633520589821328201832078170640814171401719228633,37159860451947081091712515110775002,281815159004974888111431009471082801372,568963797815958862357137024232956056943937412513287505702652778810308078658534049337749392506933896915165,568964344695422245558267909217070160493694127345941155038519968736679234503151168890679956060415564294366,8478221264718500142592347305934978021352586350580224974586095355225113333678961006506776952154335,951961515926981099645760176932887754116260788062472110479710584975563063128572356459940944849649556105440,24978190467495476760430668757238696766329661665,25802931512559109639893900303788742670275097093804817820342132579570079850474295273701,3032763288989582612308928919636215999604966,227086672304534175678803982873142826842967648478250170476991999348561927219431,27098388713229707026021020586584297,63885019202873956660026973316626836782404992930903160285580158773776870307896062620180048338028028594425287518445,402582038136814802204469488,30506001937268728167677502061062385,895967350459632627597447013163087744605456851801806739287512696913331737257911081827991647493893763737842,29202602073953252009589082536485079791489246273435849596631705398147198095136114878711,29938936276057447385418350557276409,106067228877151385419309299435674035805658289848732960367651067,826535263452120697070652147552408478346424139682901337397467327143057771433298102889193099257816773929256,137331726460502477557950694430682385091913616815688683112496317078634587799127525843156678632179666013408063477662044086326866838999470811489,826535263452120697069316384823307522301219529984775756597677220939768781971005151590164122330588088740232,6770976878199772750406264141071421817541261957884832207720485121241035770720110860073968127073590216600168909,454392566466253114336951925490311237950353680889365990271481285638820266446542127400673963200803452986519213748365794,8478229413857051953356265664028496155158872236659827374078746636738741780436974206791081122703843,607227340871925985241598937401594266363927612676037716072479173119]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1147819808664514269841678760160772042198263558892950044571462047119603685969865981081558892715008074247440122450197319268403052188210367076412963641044031876916762385934977058158837214587454236635025574073616384016183029922589001490917297407972399903362378454662560465813330313120942156362177516543491783831140207869473272376011757890371865581331500895873926914638080587128607167519426085705302073831004229857850401200469168754830653420208597481450862435248038981025339247497833384367465903031333141244745422895335433198197542898477454190940577516135394849600481059796283554841781143509111328200336090161069157855438525483683994810932325113884409849520899011689925538462971954516764157043770051511147320493909985904362748027689444225876941353696420323860400780705559756826516086518185843672829573538601353563122108918469996014004894304262459453453276148850567551662016914575892372001623711222671971072733766849787465999419704046316382624768762247440251721352727317755994042613465524871799690592290165421812071258102481103318799721348581525223737643586800898639647575015302510404988957974602967637870890852567229104304352768946592596792423168553638499259162864157803086518968667635043412092505652292329484286065179827657842150332905138231797987182385141268901766428527251631497133519895640284916632252509299497046334065790950328937608609399546853112230301380011790752173790178143112144362191710133818042417292761221850370364785789351345997023310057642889588044254653097817100085370223554381705609302269255945802778617568251007694120039825159607675619888193455184311485646799073949370795994746077081902341799586639177048059964023547672672278493260764475970929123858513467296774256819828932701809703387728384461883197207555731155295155499001676954786337407588952515622302535444820238445948172115801641214239061443399298754736892765061677720257567416901958041392880186408295799512939605137288470252765020014740407213857030346963627321063765258845436322611106041381625037916104114319821699995070718202248030378915843377332809512085289739352821048656669941422131452818174510911753514466726882412660672449692554358054370899518975444179211847381036768800082892401434236504012028923208380981801833044419637635354632766209198249423052972689236831666607021913100268050284420942159758730302410558105347206130026619193818905246676611054556701924373750642192428701424518250123083757828548936579362012607293205622511086306514938130225264978091127723663325604294414989994225213738036745768701575078398255899452713143116794756206062388630586828585769785463180089354292559175807248860538890151504779046409565651581606334841980017118355885922353987800009390663407091425266575494809268486427842934640344143119898297360673685030059616310199273096053736093530301394813766325290487240472909665199894012666018154639332136618174726366111957593817596922176410960414672348308417706310065459059319692664658086192465481274390090239821084575092299507387870068260789571356896000140626154214155084340169825799683200897026765882951799282009029838453226351397962912577249933817944845248289309587490577878300086972539198423599178122808708916735598713710362137088372926961730300466856865645162968872996718240234859945322395064698298131921650584690469438688657410803052983959402261302819393530733065542470480218223346285831665466734880376812677584617535061370730171684359760)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [100895417901870202278895169272940652001521610212337027997441441465556836760412426619274229014945966678,40888090232352581692431310604208813090269651773080783960660210971855916511336465907652316332181620675765893966424,1075146929833856964442953266234540318908840723858587764420072393247267652838788433444944298848896019442265,4660951425692861465694156901435589252734614740906633958602185528445919873992033991869764228768437748786899560,4991221952191477257376868970240333629183307101206150385822779659650418555771914735828512032503635926505859698,126335341539640237206519111262575449380539931454779465985718213107563592031602560957786739,6770976878199772750391839824472535222028995744195018860981513438787062014859628035153237685664005720014695030,55467842586212538371169206149077017356217889036703635325292462434517110339578508523478602676302183497507899812670,492563259969021465345438907113744412678117505026059314327795164183906109637069799291460512299611714150531498778930143,454392566466253114336618136773238926182149612190202201424217085046986675684669157626320737584080241141987662752754666,2046402193017340862120965957804480823933579434684403183232014586650981157299978910485613284995429335258525252031037217075233749576698,17389825943307273297681388466448858901415644978434872120664686324406092436265050898900733940804607]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 329384976349219372549428997365963459544054404659768055827359876706870961921837682730154982987808385410088950965738658613684833457001719637890882612755427820509914705703401013403728589153605001773666720638103516207215100666439287915483290716873291659421441303707290218492535052238807789313168788060518248091300463396407587921253175886486179402000319012755319837230984521877065793391400175753595359268345866257810946007427512928560878445643885946903490446135725401129146192341150912849082037841711577146065191611812285033528080003372891584376066746243479061709806091628568547179368656624674322269684948003374738495577889200092210755350703003394894873884865327227157150172586212797219044469088631468239102564980760474980122982345992778421058575325954086645478261289564560871564320769874403271387702309936876715216518028381126923529476039518129807812945476187962977093677286313287493531216697712689674741854033948629802664327234004094080800961622493786163193786184264961791586610450885036722561328644945741589823248520761100415468395024730952194372707575542861919416558649460138593137630935650948710179102877347571916830150024049007646476388952757497910167527936935082776622662178440827461016518463996311776020112878188980674246105746277676502002751883106211487082246779499578458571109513988048135173980242085217183916788394381560822912170407911158669699674499436270478364247353549902120479122544966105473266518953924145394457686456883185207232373301095818204597964187253034222452261213055548011674920745754450785295691998310656940866560579487862561287909265461085339847947072597350641458844052749002161825256309024474377498918595728810328147886326891987407047761479356235432829506162039084237977408014374181622412531636837904485564106123192196786092353164945264302054243224734363147774263078643282555638273353481288513713775276972659492333490441090007183652496884363824824695914875450131040120077146907067747974428232881119496984408712290144270608593865699549417874360639203735516372607980512999346366369847174581666010568031940231708894697435552670191356021919377490307702979395105842899609463371090459821251830726382205755873797296295150270958221122665894722535516717566876687031105508314062232730206936706095557418459095077749678780523937320893199270888231419373809153114377368649880716225244434972587287594614953012789636983344710411533776281238698692088505260870396663541585006457837019173425030263245809929693243683165681536215632423018647847162602660583279391127202797995682785513013570476876537864251249058453525488272384644607769003792103423251515678174314421627113152482886780431925423765765575551161579483078501180109128533908955064080862993742896799111605613454914946057581157346133364082772799428400564813682253454397217966049012685738249492979910424850371906685489773132368499713025414)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [916125053139232865492524879954971871237034555205230244526682395389768536256785203607130638778567648980012,12316335193099389926622945467888263183779493434123172362968925960150981049855032546298121779522862,17200721430230537551976871223209267,14036408005470609760543359786659127,44174560463046445051714038146840408746215713493808665281873402626017865016,895967350459632627597507854965693605604520703078860179321668703854933709659359463170571476343280187321682,126335341539640236102104889457919070224020069652817304058815671559598555974687658057248148,7339764534965310485278783255075835284161313551874940101410118237490618097960294522581915361648118511077273003,126335341539640236102104889457919070224020069652741068180959421387081967476455869314608617,1034939117892732814148443254439273023275172410595254895872634028823160462535051108328432315895,101486498227408918471824780681817057812590945878716530561936186080679333414181558650389177635325571073669172744288638501410350470183759013699650408525311]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 246170915854113145850641596081886035590535674252416543733218055483070256809912192956894444166018769259657608021759539892552879459553227673086111064490401328096768679889600555088544865505540189612903474753694472381270540268680326475318871408847774626992898677806246762548361339082756398015430686599359579906090349714967808062652312687951342039734940816777644659532117618042830059853469393859735516525875616967478405196003562436623181102045327040793946751838931954361875327902945721165856752322106829584466989773973548144947794811533593727985972953975716416474882755799535508785094278346157769116540357968869084600693080615307729570741331178929365620074122092564295560839310717537605280343555980501842098362566809559888396834957613094327371797241925293373491752938861508531876130678127082264038148980568490549231009565862090837641582097677448829050897369629321455681399499789112366690991211050677444037258415069821075366560234848335145949414831905226005508118805189182881737740371564040755507446010052236474865528963018584278484755173673767308264078655346620040080401909166013628025335142504283606422497644217706020761177345771391270078439565382361213020377171932587665993633541820332824886596334761681943463104340590688420624268145794758304985766120909012638209049861075033475388070329984816581587834949405821826597350728033036263056356591908262455906348589936009191283403677627487406964604431378626808652144240191774987532009250913337308615439723163423930306378309686637347714895876082674583096629466245841395098926028733064764471006498619296911657555377189606507351570750159290696400338761195812134341521585246784387311424660983751184481374154522563385614244645549353413158747159865479044511487199196406589834987165914442159803865228981039043013501933073993387392228131150786824689290210729750556813868053564499586048351879039543442694860034414524772471982771997388434151389889413467150453892471392847967163325164988678204160056473294674593580486587894942905607880287496804679868394739284845248938402988277101261662719610283396555829397667922518804067205174755940577029724120102400425478794205136805250881641332194331399993386554050448482015771722594189407560340706924872316649416093462560496987422442308924509404611100410227997912112406174424702196392968764978140116254090855354346103993319373964222871815330208316004171825541411282429985202008091018732104194280476459772655918300813411815966058306207741080528274690956105764370829919366751869997358559421737516804995009703391815354483216131246890967529989173718132322955546986290919903752030381571948730795647465648718865751215663244196261752653389611617362480775925870500450789909862198589882337101757311379916451639218033710863749213892658415379546470088766874327190184437105310660236546443221029494302162439982376412749763729681115726410280112033151963390581856)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [38182514085995975939713776090968820814410801935517284079780613290358961159085010527506448445018415935083922960081,29856964834787577506092983079448274,69453588510943373620190713292324991607735397709475163931728060385489595088766109414434284709282426579,1047162827177628525653618832619461660329190762612237813670369609289812158981437773751984959188,1034939118985498925412418244242445305848367158176146827826414681678020090743983869078282546901,8478221264719592923517761035102329721939385724827055669851342881585855526476970400891959773343446,126335341658213149370619357998634290492672111330925169281812345069019190823668131936972503,146827683122313452690717716042410700673938168261094481122294767194524568422071977958821319144785424088,143546807035138934804158962701734268625908414114754662467656111284909638923272914073986049379250843353,145734057759921946728531464928851889991261583545647874904081881891319591922472289997209562556273897178,1128900803646213898560856861939662198191766225053421662550447711128435068867050929732601476149056347680475,573444107586028821276325414538813728852989632863015447321914667026505026794892434786658912771146422267612,9247955383469784314050033488063135113089402949808295652723656120912458508234288842589937448223957212171710173,126335341598927599681113465941765946168223902510050937133004376280816907811616609561325281,16554934467505795803875300216365575427758043496437028884414372573508853323815793231503632189468386,5376637732640971327893898996010802765276533643262456476414711094334303351080683251531861490598532472204871179602143325923,1128900803646213904529039255703756982241162103309608961795295632695934739918850678413950049814231491129060,8807608129509460633406830142030192417947724155323862058874581239224448370793275836907459539608101869731294949,568963797815901824353210494678659510000354873499933290309962245755429100681689637850993190817586040909543,1356792295580307373690886933370103774330501970251166283986532937453251583474164718587225419496,949721224271989566192170607164173810834396297250295911711811958365403535665995156962456371086077603196651,69453588600580915815080203153437018664976917564258344208679340975246392814112671696456662438058766152,568963797248530267937629461603343502871662669021386839238043224850079656525580559870178744688018207125325,1034939117892732823195804559463018081325425024114134384266039237035141367327732839495839625039,4660951431707867745105479140431485385632243576413580832735063498338742189847825649109239094438004659255881558,26936159154215434277492537510375255,9248336140075954536696232634705432159050699817548872786201972188892085919414242933535430888163096438441783136,40891873363220765341790477348548449,568963797081648124156390109157073612305586536440603544515805315794250835327389885821481671634893955772281,69453588510943374530809336782394162845865940708028966250566894909529075840605353342660149658555363194,568963797081648111722702062992446010156931012129083234692979168594929531873483122444975695153914779381627,8478221253777267398780436618944599956770744688395341934501032334128345971766371351119705170620284,69453588510943374470234335434061232214072178155855181937728972346406837562631509229536743180619329405,568963797081648111722702062997873985317142939920693302526484982624827284225881327995468849422988512178046,69453588510943373013025154173882569599234742691538485913585994869985174995981441290176109100383973247,69453588510943373013025154173882569599234742691538480797438234403883736377236184490535384106051678080,7780116269235571097651842106326283152414850622649973228389409661014822847101949676830232970823837060771721089,69453588510943373013025154173882569599234742691538480797438234403883736377236184490625475892492742530,4660951425692861433089147592059887468817070382143693276133501799850824719248470510816588006639364735076773763,69453588510943374530987202478161485281546836258593732052912856645190387538989155194616796529882673028,69453588510943373013025154173882569599234742691538480797438234403883736377236184490535399501898821509,7780116269235571097651841256349356348349327562859308836598023204684118026056582266063192432121402913003253639,568963797081648111722702062992446010156931012129083234692979168594929531873483122444975695149515390693256,4660951427059959954945060913712427008258854378039707773257211920042553170559799321316746634837751668989341577,568963797081648111722702062992446010156931012129083234692979168594929531873483116400051449175589553024906,8478221253777267398780436839854417757948488434133526647993506394506678399215818119374610047807371,949721224271920300006328330228767376525832549399102310853395433361563833505343404707206447580445889638284,38182514090475191950905861949240114620764145241230978441496630834587493354666648782184113550268640448648900095885,69453588510943374470100935710033356806880832664228790104413316290755698054148978821051204678637957006,69453588510943374530809336782394162845865940560894427088995122082380067503924954922072102625656024975,69453588600573953168116513654452199580278467908888124752725135670412814270599493580025684987840933777,12359313232959519141570911742412622346833884309687073255331,69453588510943373013025154174545164223285456501208029279666763963493400524942037953527103222240620474,281816538377208333506765045753231716283,1043088755224796516406650778993186711169851029575742359413116591691729640133688914709160505276,126335341539640238642082351395012717166969150808395299625238472477891366350392398744498109,29856964829951874281743633144524734,30173958775669616609617130743986067342093342592918774101066395712517032769270824677312,69453588510943373013025154173882569577842379879254976944310241094765736503985808023106081569512730561,1034939119228332536937542463160338388886654922967475794926660988424143159847463012458974785475,7780116269236138489579614039868162305854689835055443974152449116448171485736759082534851980677469850638069702,100622011561272325788519061496607150924960422419121568897627682285526556424434759109878759386377203655,55769494325649771155254401534223484497866443597132096258390999459540774858,568963797081648111722762801050768552275523032998990672724235165254170761566963546707682746803406235611083,1034939119228436288462284443053553568572763992431790048758411280116779579010940635633657425869,2314085603502466859401370217705501828919247,69453588510943373013032568487642564658312864195633515577637876678570294022681024426063777691586375634,30660885816658496963167111741096410468330228954912217173558233331118571196893369741275,1034939119228436288462284119517737713379567276123252655403794988057804160307826058979742691304,69453588600580915815080221245950867635819117347379832863197089357374710050979148008971296759431147510,2562385147831254558394568805356509641034411809043842663385265381045187846734453077584952545454994156549424248308203892735]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 7191530267620626220816517732725699347361310778655383260762991485476571919714982292460189574288576380270372553921910486372246787607973207034362343466656113113911351267642443284483860524784448272091452426802772320989127321211124735606374398093111356731703480797145550237948084134472502146378454640620959576354367294975007500506647918800376638061742291924118539299171776242675925286394480659008657576211876811402354132132899860347448403770932218090614556808716504118667165021603779611872977904257319965565295481622582191407203838659528634464160960140827364869581340514636678351556663599268344694731834579882982060695665828995883205005975526400564712397972669383427908158273645335054843959870874840083900261424310576522204547230412621951392483542293334480197172670926088279450578780399945357894926312084091284949510228324635683594070979068776019290478431887142654110777404380301944651959305770592916289167225545932233529177174819136090727492988260161642252500143589053081368674862279612636230813976867163581548739394885495968357153050517093858494050041996671853007620296407958181011494268259149471803682134605236715941850875303596382708383219914753881204983454119305648482056977785898246653514249835376857429867046275664877695748632146889368068919853599618695423154055590902070686508406845816677911652183329372111263947330903805967035842737020317077105627488240627900277623796561541209224419909904318216851364282976935881079615044848599359912056881194180340436255389292749749785491913987593951533480621034747754127736205179609875337274980431132657290427624235433037873836019840704909308465050242741965975867444759746813625372506211056537250144677354695398407445392679237466090650988741205633457593524208230597981751973212904002851887117687385199576151634255305948404433153173997398844033530001779288835083527976195539771657963885834926942403002663254756816434196504114786529682217600339702136023150021125733799129780882754548585812479825196976266417907599983756910764283328833346182583208143556273194580732225474864874059406905028970586435284562023110781191716393901780424089596564216356210956063406492164259626569987471012096601463987240108733295776995108761469934142386497203567297076097687357545421190586738768262550769533873538170732530790538322179962329190127706619654040402398805887089110582417556383343349659364088341209596545218174517536255902491705623166244339037180808816270946593606673795348316211795213754010051222347291290910067068411026158616799999979559433472157590711897929953402528212585858778693492874557678306455770932090056685555288395156285860526274908702110538943264267240493246284417425167711457695472054924662324425392700188185686454429600426081715548106746781077195066331319532489275984006867242799795716651088233282767828160917677965760077529042941211564277296945630882547348217401226548413539688621137365434247468386716812554079162319059048453708709808027533012564290466599127213261703936689857624741616947571341045837179662331205519914015875480400754739285215461713917221784722714910572777713008665003138435813409039451716885515161939409618148148708054696618541529433037)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3149771913154147700823776876185874706384451553444971937874518559534588299871793275,568963797081648124156997245063464449882489970974787397927831662657936069302696086402369608460804695371911,8478221253777267213505856833661346788918478241339010730059846082102872625146347998219249849053325,18290423934190685313321521802331234191425794931419896160299003666743256789519001703861483200426129,1075147476746760331226419702482735922925364954170229466577102995129558916531499192677991736984273160351926,126335341539640237206519111262575449380539931454774005514920949199338327784772628396486902,4660951425692861371978068302025300357414236671302292688272841768617555587634566391019521602525090814217007394,126335341539640236102104889457919070265927898709350442166453991949495328362932218403860787,1287211732179677780249044464292401482728803735293931894,126335341539640236102199255856084517431286992967819403676733057929398039001973951299694971,126335341643397189923847942614235274454267956071581532348002738233528402829925396525461885,38182514085995975939713776090968820814410801895072424150173449326522288359262449857432334834423452460160783593857,69453588510943373013032568487642645541445682739134603604032612946065766792842229822715168055617499522,69453588510943373013025154173882569599234742691538480797482808666373233871274795220333947161537524100,15421794621538114758557725763906136504148005792533835057076789553437203686015736328583,15421794621538114758557725763906136501955574908790510197869251319659652155175082242440,12316335193100664817942851408581879888786875406477761897125334698268117613334554731336142881403273,1034939119228332536937542395757180711895413024215628139012469603321316631764764649973251944843,6807799600299044330475390500061805754495039198948040563905345843638669,100895417901870202278969285256751406530910587156344696850302395134248713165501758917371757317362659727,34401264526974030852446775298765200,3288105365504759704776342024594,3644650234838350151290476474771,69453588510943373013025154173882569577842379879254976944310230202406275839023106726850643225074577812,1034939117892732836765190043927541230095715704438900215525045394508711129904621905172876079510,16821932846996395246220933685945902554907161194157335150524054931305181886932932486500109927952791,4753961791487842728443412230552,7780116269236138489579614039868168639007565591624419959500012552505348549545399350141573360533689336898630042,1727532843273183841392848462885707068947975274842719468617324294542078813577670206320967528859,126335341539640236102104889457919070241981194381683597851686615965439031085869763687199132,126335341702682739613353834671103618778716164892455764496810707021730685841976918901109149,126335341539640238973366176040959778963842547631850935115273013058629045306121174936301982,126335341539640238973366176040959778963837432197692521342891703142069920998193561486864802,126335341702677311638207112590476495131703026993562249465149469433148804212601358370582948,126335341584109830982947717491813436833178986502147092855684368811513003293123750507164069,126335341584108021731553384426259943536538225753586885512173968177699886768373626864513446,124841793167345055028424347603039042096412487864189545419258350513692272514120418095018407,147921308484704958652985493833491454124156343020931482043297798947510924473731209828231593117364629928,5538028350021806774994782182782951708621671015757149005039127817980130671384743240697380111440960266155173091568066343338,115932766634755895996866235869991991791229672510118556441740085318463061956037623254107016731035808171,8478221253777267213505856833661355016843195481943873988346874265144762969870811787513023562887599,949721224271920300006328382104528863964187021127815055666796370141702784577490610920874776091139372069296,115932766634755895996866235869991951344726649218596382788180276325188690864817967752691920344501563825,1128900803646213905523685728523329383141890639594046689430210860876954426673965084396771666992572678648242,913885308397055061281056641185217259127471520518087472807394924687733821591575359974218871465193574085043,124681769533896398189375232863831508347593260402558514721022099004415863697028611889437037633359425972,115932766634753409259030238973915083932792474515824567872959028351531392492282041534138563067004432821,64636589532065235913876109338046576464000061216431714035108767303862294122862375629051859300490056395803125199286,20121408225035809368855145282580919,14117814982353881293136514077209016,9927211731229301491810862358518313124403322797588872620794590466384365921449578975955837098008319302119305657,15578148473816801563700298588402106,15421794621538114758557725763906136501955574908781868349914965830532098406136141689275,140912772146013924049421119386215297468,14151949052094225585554960433348626873135356611841168482009170328542257493091894987054269857903037,69453588510943374530809336782394162845865940536374498435140900352634848282155004975436656744834642366,4660951427059959954945059517411740980606091658659063036083488251901662771263873362876052469755375624617308607,137805273882594470767704987268524779590259754572883912796226013663385067754263598185270982520453837248,115932766634755895996866234964482830645802872452762883073873383969832676234654087696625400516859507137,126335341539640238973366176040959778963837432197692521342404846060449437967033358841131458,8807608129509460633406830142030192415297318751838119391332676064317088443093580309378642703182653076621341123,111831671525785261900942956798007336903637557899097893381815341931813058352036349487101285700861014468,1077386674576034768652660546292918410863951130963865496457575494648075348835516742613785517824293719880133,568963797815901824353210450214497242870935830848675020035407450811091929948130287339640127305392217764294,69453588531314729972855142602760010092608158053811617998661867640871515250532305616113140734722421192,1536580894353880085613200130526896476183589928456362342257060160748122711428459355446907960220237822254332791112722993252293036783916206344221129,8478221256264005123639545100021082695457866764741996393187120612837111502274369364973088080507338,1727532843273346878467279827364383151259099364851526458553344166876215420516652354958568567243,4660951431707867745097024038246959895156684511546522256658583530297772497977375591935687637886167995075637709,116206172975351285749687961252242579634343896760926223891292608767981142043969068147122481635342266830,124841914813908560868521903175986404333839666203167363144104508801664418786132220657807830,20716312328555832020315065727212030165136994843429608379734900350040134311391834093125988270236558602942071963453380555561443418072789464,112398341733758781994951199263840174042021885703360389022934172258945447336407189798040681853761251011412178660225565338581958304549402948069,124841793167345055028424347604043476462769169459933844273532934184134693395251765619995110,20991059103942353009572361582723438051054454373723371642077619875873197997100373762951221771890372636925171101613966275752424,18418250380649432011517205115318763,15578148459308954308956952320291308,69453588510943373559474891574597157638622362352217623755753377751798331105471493213903808238899540462,38182514085995975939713776090968820814410801975960495089621215394443793727979571238972130550560541816466035552751,4660951431707867745108960403078934151717338256133209370846257172572682465785964476907434353775413911433097726,5189593357171353306161314116095]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1920410166731268876084812076552196546398446558839904074861734435032573720453777638289780715866958574190723746961022033885351989834396852750037102733467013323984996364096004380131879001111350048655952018838108329223758364350633462092425338106766260014762141195457062603454816633019600838142247219439467000057623137166725822298528621330691257166714541855474729046618935185263547882762374400916661266194545117935718238008054435475786949131315377689805986614106409568281066621951204241867334763696059859403676639306231971980922412558762268201692332329099926573115541301504804571725025690981901672754321904685527497577393996277682821778382121331067092452928209655489384018602470625174883706321880583961833756478193738770666817036476549973538763082054480235632440632014021573199018147125349702356304238281030805429918122161286606287240346391292294067916596861833076043179047961386817173159325480054865011180211926067458240002283523777281240467726036729350166825255428145069549974571413002773374371517057271790830755030300151670309238383112271483875299749001545302249922420234438988927099892022527085604325105748759271156911709696570446121963639036623419557864716156359270897158862651160912618960287140495579026730642783053106034277957193319421537803555501887353835034671002841034240371380086101080548074145061187436083140214257022226285877121610404247088731314032634347860388831631164176556094814476194439163972462268941695598436725947569570525258729673994593513964480380279625454068105573062660708999345923894210152444617428716567344449241732321824953696086860771434026267872276352109855642966494705438399401995033966373489557874557596449606624693084029471798676834396891711369117673046582244839081440242457269778626474740000255237609026295869722384554812654361366232843505208807435747390257500851763797886704313688953774033143209780807395595404917135800822674785104413625058393440257327606858898425068330156215093481142091933460057540171876022631991726015110352237241608445750483355736387326531834224611877184369301383251747758461029857274393028683226113827002406903144519209596398014455690747315657607720864551831974197311444779842823651902031278264856034897503569040186166733104544814732679776233634820689606995546370609640773639046891433773897636454905173199513499386778518620114254729957641698280635657964460919771198824468864326802914191280314206404669240222068772232971229862504759553183337736413045863006360019268524072686931881732093675219324824495941859434603439151392992961842012604882763202744412889874693262580401571797729133120371390971408149887291856561418148669313360731699901185415791838327336976281103327901334901582778169832845972674027830883945393814163972948651560492556088819981602786323272646729846649120708905766322989715493115039270909661437435363391784391715039078097876767723700915402187640932674990438562989826412414865602659938554946278740269801314154442563879296022045659588940270972250235173198032146535872860636146261170670670307643476788514963579718087491217695251651189704338538501498875252247932269140761189549406987952856967450270519907038395804869917871750491995968149378781367813529745711650653946717433029520443843229346588738504948088777218829063986913833483518077710117108524445038916535269503056533727470338173697667845511273952169436044101711391572295141393442048781737305662733844)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [10348591241187788976277780927380332439357633038,1034939117892732823195804559463019085710766488533591070973225904302877061161397648450021077526,244598073098117429784607505371421389336,1508705228632753801461292937306228166122426869520544299,15421794621538114758557725763906136501955574908781868025317161039262430637511506244334,16855307644432659451435154588266090870333528324623997016797168916948696289852298910675182255452915,126335341539640237096091169713926428781583837658341612234787740860048183799572674665100154,69453588510943373620183293551583593449206075445803022939673614616679803215931506075096816538110505873,1034939118256998090823573446062480261833620277697142231728862456962884515505555294256824955795,126335341539640236102104889459124322862922499519596156606716680611934151465661422157018109,844744280180268290357039957302533731054172488775996699077284191762513473987188308673644389388479161856824674741311805373620052790441690989841485618233848831]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 29947026047938292897533164861018524090551297800970971271380323426126041973761766909197433642107621226430709430132357832701376664108516879124766057571993453258728098686356151686654843627878573788470024158512079753557883901008348776858535567831066470142890583783815066467261669583641151908731867073056037936145519006497736464962585722501107436582561216069152427232362953339118305110534753727247794926291878358072969471072516578081118828563986606597788461262200881348713317900049568703576617992389175102116781552030540543678237359493783989982479937398465611240354662883600341512871821631472246248079673438407436798154738991461860932976770625743835592902556004789531317690140587291164092912461307972490843313474762333940914411676845706280607243649783119594446166982644685628221843735148374255510478050870932420022164830785955355556174850853446000910351179763019143230184235245069455648571071115826737052455641119579576299584869320559641487701089764388787674891087966644957677902716068996141121160144232855970463273019924599024822113190710741458997106906557606640688395331874119797610265641565453726523467181513428272454161046144578277704934757831854232782896934513679822333766803345142607232105016919248949518706199932652516366127092232096789835609211078186314133420938228753695609861609536992757231580414675932850310617478905683141222837837743127716867778653076197173555582362710297814792443190084150680148591323320340512436397909328090931594419467164174436229154889033652245093301842502256619653961850966025652072276838700640866567082172314970605346004748438149393606399524008515884186641316097069458395027127299878084608824977518598577340063496874885157461655549672394475049419028156412620497637433237241668980789975250352144056976883869359370559260058800813667513563475384028291229785650309255359281832908911801710915611117048132207465850843023469955110202002468641672112226419385205922519356214588738950030902515683829489435342838520838497079608237530004570286409813208010198717194966186011800789375123381310831945010326918112066292918568104172532509194404186355831277481560957839825206423132510155115919199337642567319077115774583793244282750827973260331328629577105545850843223013707450556518651805554294819691538719916071089994713397440089760347153261900896110883027927594648995553639173303100698868374691453025307938353527589598605532179203138231110420197496719259850693107636961255355960316704788628500734453675992244306190667627176924545333249723242689397404483978169235413624353531007949906029319207913733264657574416781295441325208657255476537638719722750863079555305798124982520325378689345921943955420960390581575698633543874895401679401770233832256232002531754306064853030853741576816288196517384863787683667706943730651649742766645421678092279025294208897476663369596376425962353942091152126210730711998717472228388022821273)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1882543288761976899238003633289323303461373890232161624184223759675589677430191170]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 67 s18 13312 (Replay.Compact.unpack 67 13312 3773260330131982483640277153595948009359008705472616685950305334375825205930895687144916084231361205349285986920924172166167348307676122883259484013662190121117263564994186141043011275345786325221757389567604344967553551922867305930111394979102995816443448745755511066822346708580746718230610362970755754495854458937979517874377359331284360223987276412909551352570974104)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525367594646634398010165657893303585629083343252307554345700559300067336 := by
  have h := step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))))) 13378
  rw [show get s19 13378 = 32566525367594646634398010165657893303585629083343252307554345700559300067336 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525367594646634398010165657893303585629083343252307554345700559300067336)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b13 : f 13 = true)
    (b20 : f 20 = false)
    (b22 : f 22 = true)
    (b32 : f 32 = false)
    (b36 : f 36 = false)
    (b49 : f 49 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b91 : f 91 = true)
    (b112 : f 112 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525367594646634398010165657893303585629083343252307554345700559300067336 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525367594646634398010165657893303585629083343252307554345700559300067336 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=27 ∨ z.val=40 ∨ z.val=45 ∨ z.val=64 ∨ z.val=72 ∨ z.val=99 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=183 ∨ z.val=225 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b20,b22,b32,b36,b49,b61,b63,b65,b76,b77,b84,b86,b91,b112,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b32 : total t p u 32 = false := by
    have eq : total t p u 32 = true ↔ (∃ i, q i = (fun h : Fin 6 => (31 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 31 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 31 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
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
    exact eq.mpr (j8.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b91 : total t p u 91 = true := by
    have eq : total t p u 91 = true ↔ (∃ i, q i = (fun h : Fin 6 => (26 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 26 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 26 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b20 b22 b32 b36 b49 b61 b63 b65 b76 b77 b84 b86 b91 b112 b113 b125 b127
