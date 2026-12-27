import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 4309253)) (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 21441483431939)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 2 [4, 6, 10, 18, 34, 66] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 19] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 12, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 8, 36] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 12, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [2, 20, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [2, 22, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 23] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4292879))) (.fork (.fork (leaf 79716807745551) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))) (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 23, 39, 55] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4325653) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 47832447000599))) (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 42] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 2, 42] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 3, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232))) (.fork (.fork (leaf 4227353) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214231765019))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4325661)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870927) (leaf 52228882915343)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 45] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 53328528793625))) (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (.fork (leaf 53328528777241) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 70925010083873) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 31339772715047)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 2] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 2] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 3] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 27, 51] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 4374825) (leaf 737863646672391243276268879882)) (.fork (leaf 4358443) (.fork (leaf 95111044505643) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 34637770711055) (leaf 96211495673895)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 4292911))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416605737)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26941055115281) (leaf 35737416605713)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (leaf 4358453))) (.fork (.fork (leaf 65425170161715) (leaf 30239992635415)) (.fork (leaf 65424633258023) (.fork (leaf 34638307581975) (leaf 65424633159703)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 35738356228151)) (.fork (leaf 66528439902263) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (leaf 66524279136281))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 31339638497305) (leaf 66524279119913)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 66524279021593) (leaf 34638576050203)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 35738356244535)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 34638307647519)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 35738356260897) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 802244386511814693860875452420))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4391237))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 807196751205662006868798095366))) (.fork (.fork (leaf 44535523123271) (leaf 52232641437767)) (.fork (leaf 4260167) (.fork (leaf 4391239) (leaf 812149115899509319876720754696)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 2] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 2] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 51] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 3] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 39, 43, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115309177476872504115208) (leaf 4227401))) (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 59928820162635) (.fork (leaf 59929625469003) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 54] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 46, 54] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4391245))) (.fork (.fork (leaf 52232104534087) (leaf 52232104501263)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 53332689952847))))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 44535523155985) (leaf 53331750412361))) (.fork (.fork (leaf 44535523123217) (leaf 53331750412305)) (.fork (leaf 53331750395977) (.fork (leaf 44535388905489) (leaf 53331750395921)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 831958574674831012416107118608)) (.fork (leaf 831958574674898568059919368264) (leaf 4227409))) (.fork (.fork (leaf 4292945) (leaf 4309329)) (.fork (leaf 4342097) (.fork (leaf 4391249) (leaf 50033618231379))))) (.fork (.fork (.fork (leaf 48934106603603) (leaf 841863304062557166928214507588)) (.fork (leaf 65426780905495) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 66526426882133) (leaf 48934106603545)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [41, 42, 43, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 58, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [35, 59, 11] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882121)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 67626072629275)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 61, 13] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 37, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 70926889394269) (leaf 53332690034767)) (.fork (leaf 53332690001999) (leaf 53332689936415))) (.fork (.fork (leaf 52232641437727) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 15] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961))) (.fork (.fork (leaf 4325729) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 876496006111077417330701516834) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 64328209031237))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 65428391780451) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 50 [52, 54, 58, 34, 18, 114] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 49 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (leaf 59930564993069))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 61030076637231) (.fork (leaf 906244044492249402425136169038) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4334095) (leaf 65428794531939)) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415221) (.fork (leaf 68727597867109) (leaf 68727597867093)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 61, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 61, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (.fork (leaf 70926889590901) (leaf 66528440377399)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 931005867666333555936184696888))))) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4358521)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 27] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 51, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4391289) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 137997098901619))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))))) (.fork (.fork (.fork (leaf 137996964618299) (leaf 137996964552763)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4235779) (.fork (leaf 70926889590881) (leaf 70926889590849)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 45] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 29] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 125] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 29, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [57, 29, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 29, 125] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 950815326183454877938036244544) (leaf 950815326183454880137596502080))) (.fork (.fork (leaf 4227457) (leaf 4292993)) (.fork (leaf 4358529) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56, 48, 32, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60, 56, 32, 128] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 83022322917507) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 970605443289509498214958530568))))) (.fork (.fork (.fork (leaf 4424073) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 76, 84, 100, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 131405532487823) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4571535) (leaf 88520417992841)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [69, 67, 79, 87, 103, 7] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 117110136283269)) (.fork (leaf 1000319631452539333066965942292) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493))))) (.fork (.fork (.fork (leaf 4473237) (leaf 1005262323854377006304043515926)) (.fork (leaf 4473239) (leaf 4522391))) (.fork (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 66, 90, 106, 10] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 67, 91, 11] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 3 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (.fork (leaf 121506840682651) (leaf 121506572230797)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 88521357615247))))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123705863938193)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 70, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 95] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 141302345244833) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 99517413531813) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 4456871)) (.fork (leaf 4555175) (leaf 129204361732267))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 83 [84, 81, 91, 67, 115, 19] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4555181)) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 131404458745903) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 106114751783085)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4473269)) (.fork (leaf 136902151184565) (.fork (leaf 1089462194798065810292098662456) (leaf 141303955857593)))) (.fork (.fork (leaf 4473273) (leaf 4555193)) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 106115557187757)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [90, 92, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84, 76, 124, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [92, 96, 124, 128] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [85, 77, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 139100905971885) (leaf 106115691405487)) (.fork (leaf 106115691307167) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4555199)) (.fork (leaf 106115691389089) (leaf 141300197744825))) (.fork (.fork (leaf 141300197744801) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326301760) (leaf 4571585)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 90, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87, 79, 127, 31] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 30 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517)) (.fork (leaf 121510330736837) (leaf 4424133))) (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 119311441666247)))))) :=
  ⟨⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4587975) (leaf 110514274869385)) (.fork (leaf 128107668906183) (leaf 128106595147913))) (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 128106595131529) (.fork (leaf 128107132035209) (leaf 128107668906121))))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4587977)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [104, 116, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4407755))) (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4538827) (leaf 4587979))))) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 131405666967751) (.fork (leaf 122609439695047) (leaf 131405532717255)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 131406606491851)) (.fork (leaf 122609439694991) (leaf 131405532717199))) (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))))) (.fork (.fork (.fork (leaf 4407759) (leaf 114912858317001)) (.fork (leaf 123709085573325) (leaf 132505178595533))) (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132506252353743)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 120410953392339))) (.fork (.fork (leaf 133605092925651) (leaf 1153833264669796396540917596242)) (.fork (leaf 4473299) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 105 [106, 109, 97, 121, 73, 41] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)) (.fork (leaf 135804653068487) (leaf 135804653068375))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163730740281207899548793618518)) (.fork (leaf 123710025179351) (.fork (leaf 4473303) (leaf 123709622509781))))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 136903762043081) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 136903762026697) (leaf 136904298930377)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 110, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 43] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 122610245001371))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 123709890977997) (.fork (leaf 139103322218715) (leaf 121510733455565))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053652125)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 1178595087991454503742496538716)) (.fork (leaf 1178586625400023222798062420060) (leaf 141304224555229))) (.fork (.fork (leaf 4424157) (leaf 4489693)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4456927) (leaf 4538847))) (.fork (.fork (leaf 4587999) (leaf 123710025212121)) (.fork (leaf 123710025179297) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102, 126, 78, 46] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 2 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008828317795) (leaf 127008828055651))) (.fork (.fork (leaf 133605898084451) (leaf 133605897822307)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 97, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [121, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003))) (.fork (.fork (leaf 128108474425541) (leaf 131407277777123)) (.fork (leaf 128108608643271) (.fork (leaf 135805726941411) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 136905372803273))) (.fork (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296)) (.fork (leaf 141303956250857) (.fork (leaf 4424169) (leaf 4473321)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (leaf 132507057873069))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 132507192058063))) (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4456943) (leaf 4588015)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 119 [117, 115, 127, 103, 87, 55] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 54 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4506097) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (leaf 135805995344051))) (.fork (.fork (leaf 138005018599603) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028053)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 89] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (.fork (leaf 136905775538391) (leaf 1242968575382764907675556167798)) (.fork (leaf 4473335) (.fork (leaf 136905641238745) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4497955) (.fork (leaf 4588025) (leaf 139105067229403)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163771) (leaf 139105067032699))) (.fork (.fork (leaf 139105066770555) (leaf 138005018534011)) (.fork (leaf 138005018271867) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4555261))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [121, 93, 61] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250849) (leaf 141303956250817))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1267728283084220674327277207680) (.fork (leaf 4489729) (leaf 1089541))))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),(Wedge.Fifth.gone h fit 3 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 5 (by decide)),⟨(Wedge.Fifth.gone h fit 6 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 19 (by decide)),(Wedge.Fifth.gone h fit 20 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 27 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 31 (by decide)),(Wedge.Fifth.gone h fit 33 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 34 (by decide)),⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),(Wedge.Fifth.gone h fit 40 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 43 (by decide)),(Wedge.Fifth.gone h fit 44 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 1957999)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 99515533533201) (leaf 137998441078801))))) (.fork (.fork (.fork (leaf 138000454344751) (leaf 138003138699351)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 14227767307)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 25 (by decide)),(uniqueC h sub rfl (by decide) 7 60 (by decide))⟩⟩⟩⟩,⟨⟨⟨(uniqueC h sub rfl (by decide) 22 60 (by decide)),(uniqueC h sub rfl (by decide) 42 60 (by decide))⟩,⟨(jointC h 4 0 7 0 (by decide)),(jointC h 4 1 7 0 (by decide))⟩⟩,⟨⟨(jointC h 4 0 22 0 (by decide)),(jointC h 4 0 25 0 (by decide))⟩,⟨(jointC h 4 0 31 0 (by decide)),⟨(jointC h 4 1 31 0 (by decide)),(jointC h 4 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 15033524320)) (.fork (leaf 16107044875) (leaf 16643981323))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 116557896908816) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 17046855806))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12885426211) (leaf 12886237248)))))) :=
  ⟨⟨⟨⟨(jointC h 4 0 42 0 (by decide)),(jointC h 4 1 47 0 (by decide))⟩,⟨(jointC h 4 0 55 0 (by decide)),(jointC h 4 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 4 0 62 0 (by decide))⟩,⟨(jointC h 4 1 62 0 (by decide)),⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩,⟨(jointC h 7 0 62 0 (by decide)),(jointC h 8 1 62 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 22 0 (by decide)),(jointC h 16 1 22 0 (by decide))⟩,⟨(jointC h 16 0 25 0 (by decide)),⟨(jointC h 16 0 31 0 (by decide)),(jointC h 16 1 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 15033720928)) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912769148) (.fork (leaf 17046683683) (leaf 17046986878))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 131953073193006)))))) :=
  ⟨⟨⟨⟨(jointC h 16 0 41 0 (by decide)),(jointC h 16 1 47 0 (by decide))⟩,⟨(jointC h 16 0 55 0 (by decide)),(jointC h 16 1 55 0 (by decide))⟩⟩,⟨⟨(jointC h 16 0 59 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩,⟨(jointC h 16 1 61 0 (by decide)),⟨(jointC h 16 0 62 0 (by decide)),(jointC h 16 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 22 0 25 0 (by decide)),(jointC h 22 0 32 0 (by decide))⟩,⟨(jointC h 22 0 32 1 (by decide)),(jointC h 22 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 22 0 38 0 (by decide)),(jointC h 22 0 41 0 (by decide))⟩,⟨(jointC h 22 0 42 0 (by decide)),⟨(jointC h 22 0 47 0 (by decide)),(jointC h 22 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 139649654702126)) (.fork (leaf 12080144436) (leaf 109963242962996))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 139650057355316) (leaf 12885450816)) (.fork (leaf 13087801408) (leaf 116561118134336))) (.fork (.fork (leaf 123158187999296) (leaf 131954281152576)) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696)))))) :=
  ⟨⟨⟨⟨(jointC h 22 0 59 0 (by decide)),(jointC h 22 0 62 0 (by decide))⟩,⟨(jointC h 25 0 32 0 (by decide)),(jointC h 25 0 35 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩,⟨(jointC h 25 0 55 0 (by decide)),⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 25 0 62 0 (by decide)),(jointC h 31 0 32 0 (by decide))⟩,⟨(jointC h 31 0 32 1 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 31 0 47 0 (by decide)),(jointC h 31 0 55 0 (by decide))⟩,⟨(jointC h 31 0 59 0 (by decide)),⟨(jointC h 31 0 61 0 (by decide)),(jointC h 31 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 14227767363)) (.fork (leaf 15033983072) (leaf 16107044931))) (.fork (.fork (leaf 16644595832) (leaf 16913031292)) (.fork (leaf 17046683715) (.fork (leaf 17047249022) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 131954818023496)) (.fork (leaf 136352864600136) (leaf 138551887888456))) (.fork (.fork (leaf 139651399532616) (leaf 139651667968076)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 131955220676686)))))) :=
  ⟨⟨⟨⟨(jointC h 32 0 38 0 (by decide)),(jointC h 32 0 41 0 (by decide))⟩,⟨(jointC h 32 1 47 0 (by decide)),(jointC h 32 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 32 0 62 0 (by decide)),⟨(jointC h 32 1 62 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 55 0 (by decide))⟩,⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩,⟨⟨(jointC h 35 0 62 0 (by decide)),(jointC h 37 0 62 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 139651802185806) (leaf 123159530176596))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 123159664394326))))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 139652339056726) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 139653010145376)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 139654083887216)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 59 0 (by decide)),(jointC h 38 0 61 0 (by decide))⟩,⟨(jointC h 38 0 62 0 (by decide)),(jointC h 41 0 47 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩,⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 41 0 62 0 (by decide)),(jointC h 42 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 42 0 55 0 (by decide)),(jointC h 42 0 59 0 (by decide))⟩,⟨(jointC h 42 0 62 0 (by decide)),(jointC h 47 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 47 0 59 0 (by decide)),(jointC h 47 0 62 0 (by decide))⟩,⟨(jointC h 55 0 59 0 (by decide)),⟨(jointC h 55 0 61 0 (by decide)),(jointC h 55 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 138555109113976) (leaf 139654620758136)) (.fork (leaf 139654889193596) (leaf 2236427))) (.fork (.fork (leaf 2301963) (leaf 2302091)) (.fork (leaf 2433035) (.fork (leaf 2482187) (leaf 2531339))))) (.fork (.fork (.fork (leaf 2629643) (leaf 2695179)) (.fork (leaf 2727947) (.fork (leaf 2891787) (leaf 3088395)))) (.fork (.fork (leaf 3121163) (leaf 3285131)) (.fork (leaf 3514507) (.fork (leaf 3530891) (leaf 3743883)))))) :=
  ⟨⟨⟨⟨(jointC h 59 0 61 0 (by decide)),(jointC h 59 0 62 0 (by decide))⟩,⟨(jointC h 61 0 62 0 (by decide)),(endpointC h 4 0 7 0 (by decide))⟩⟩,⟨⟨(endpointC h 4 0 11 0 (by decide)),(endpointC h 4 1 11 0 (by decide))⟩,⟨(endpointC h 4 0 19 0 (by decide)),⟨(endpointC h 4 0 22 0 (by decide)),(endpointC h 4 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 4 0 31 0 (by decide)),(endpointC h 4 0 35 0 (by decide))⟩,⟨(endpointC h 4 0 37 0 (by decide)),⟨(endpointC h 4 0 47 0 (by decide)),(endpointC h 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 0 61 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩,⟨(endpointC h 4 1 21 1 (by decide)),⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 35 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3940363) (leaf 3940491)) (.fork (leaf 4071563) (leaf 18858770448))) (.fork (.fork (leaf 25301221392) (leaf 30669930512)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 2236451))))) (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2482211) (leaf 2531363))) (.fork (.fork (leaf 2629667) (leaf 2695203)) (.fork (leaf 2727971) (.fork (leaf 2891811) (leaf 3088419)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 0 47 1 (by decide)),(endpointC h 4 1 47 1 (by decide))⟩,⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 7 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 16 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 0 11 0 (by decide)),(endpointC h 16 0 19 0 (by decide))⟩,⟨(endpointC h 16 0 22 0 (by decide)),(endpointC h 16 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 0 35 0 (by decide))⟩,⟨(endpointC h 16 0 37 0 (by decide)),⟨(endpointC h 16 0 47 0 (by decide)),(endpointC h 16 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3121187) (leaf 3285155)) (.fork (leaf 3514531) (leaf 3530915))) (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 20738064430) (leaf 22080241710)) (.fork (leaf 25301467182) (leaf 29327999022))) (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 34159837230) (.fork (leaf 18322194484) (leaf 19932807220)))))) :=
  ⟨⟨⟨⟨(endpointC h 16 0 61 0 (by decide)),(endpointC h 16 1 7 1 (by decide))⟩,⟨(endpointC h 16 1 21 1 (by decide)),(endpointC h 16 1 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 47 1 (by decide))⟩,⟨(endpointC h 22 0 7 0 (by decide)),⟨(endpointC h 22 0 11 0 (by decide)),(endpointC h 22 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 22 0 25 0 (by decide)),(endpointC h 22 0 35 0 (by decide))⟩,⟨(endpointC h 22 0 59 0 (by decide)),(endpointC h 22 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 22 0 47 1 (by decide)),(endpointC h 22 0 55 1 (by decide))⟩,⟨(endpointC h 22 0 61 1 (by decide)),⟨(endpointC h 25 0 7 0 (by decide)),(endpointC h 25 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 18322292800) (leaf 18859163712))) (.fork (.fork (leaf 19932905536) (leaf 20738211904)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 32280936512))))) (.fork (.fork (.fork (leaf 33354678336) (leaf 2236483)) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2482243) (leaf 2531395)) (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2891843)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 61 0 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 32 0 7 0 (by decide))⟩,⟨(endpointC h 32 0 11 0 (by decide)),(endpointC h 32 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 32 0 22 0 (by decide)),(endpointC h 32 0 25 0 (by decide))⟩,⟨(endpointC h 32 0 31 0 (by decide)),⟨(endpointC h 32 0 35 0 (by decide)),(endpointC h 32 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3088451) (leaf 3530947)) (.fork (leaf 3743939) (leaf 3776707))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 18322358344) (.fork (leaf 18859229256) (leaf 19932971080))))) (.fork (.fork (.fork (leaf 25301680200) (leaf 28925558856)) (.fork (leaf 33354743880) (leaf 34160050248))) (.fork (.fork (leaf 19933020238) (leaf 23691116622)) (.fork (leaf 34160099406) (.fork (leaf 19933069396) (leaf 21543682132)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 0 59 0 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),(endpointC h 32 1 37 1 (by decide))⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 0 55 1 (by decide))⟩,⟨(endpointC h 35 0 7 0 (by decide)),⟨(endpointC h 35 0 11 0 (by decide)),(endpointC h 35 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 22 1 (by decide))⟩,⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 19 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩,⟨(endpointC h 38 0 61 1 (by decide)),⟨(endpointC h 41 0 19 0 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 23691165780) (leaf 32281100372)) (.fork (leaf 33354842196) (leaf 34160148564))) (.fork (.fork (leaf 19933085782) (leaf 28925673558)) (.fork (leaf 33354858582) (.fork (leaf 18859425888) (leaf 25301876832))))) (.fork (.fork (.fork (leaf 28791537760) (leaf 31610110048)) (.fork (leaf 33891811424) (leaf 34160246880))) (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 19933298800) (.fork (leaf 20335951984) (leaf 20738605168)))))) :=
  ⟨⟨⟨⟨(endpointC h 41 0 47 0 (by decide)),(endpointC h 41 0 47 1 (by decide))⟩,⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 19 0 (by decide)),(endpointC h 42 0 22 1 (by decide))⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 47 0 11 0 (by decide)),(endpointC h 47 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 21 1 (by decide)),(endpointC h 47 0 42 1 (by decide))⟩,⟨(endpointC h 47 0 59 1 (by decide)),(endpointC h 47 0 61 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 7 0 (by decide)),(endpointC h 55 0 11 0 (by decide))⟩,⟨(endpointC h 55 0 19 0 (by decide)),⟨(endpointC h 55 0 22 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543911536) (leaf 23691395184)) (.fork (leaf 25302007920) (leaf 25570443376))) (.fork (.fork (leaf 26912620656) (leaf 29328539760)) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 31476023408))))) (.fork (.fork (.fork (leaf 32281329776) (leaf 18322751608)) (.fork (leaf 18859622520) (leaf 19933364344))) (.fork (.fork (leaf 20336017528) (leaf 20738670712)) (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 28791734392)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩,⟨(endpointC h 55 0 59 0 (by decide)),(endpointC h 55 0 61 0 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 7 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩,⟨(endpointC h 55 0 31 1 (by decide)),⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 59 0 7 0 (by decide))⟩,⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 59 0 22 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩,⟨(endpointC h 59 0 31 0 (by decide)),⟨(endpointC h 59 0 35 0 (by decide)),(endpointC h 59 0 21 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 30133911672) (leaf 32281395320)) (.fork (leaf 33355137144) (leaf 19933397116))) (.fork (.fork (leaf 21544009852) (leaf 32281428092)) (.fork (leaf 33355169916) (.fork (leaf 18322800766) (leaf 18859671678))))) (.fork (.fork (.fork (leaf 19933413502) (leaf 20201848958)) (.fork (leaf 20336066686) (leaf 20738719870))) (.fork (.fork (leaf 20872937598) (leaf 21544026238)) (.fork (leaf 22080897150) (.fork (leaf 22349332606) (leaf 22483550334)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 31 1 (by decide)),(endpointC h 59 0 47 1 (by decide))⟩,⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 61 0 19 0 (by decide))⟩⟩,⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 47 1 (by decide))⟩,⟨(endpointC h 61 0 55 1 (by decide)),⟨(endpointC h 62 0 7 0 (by decide)),(endpointC h 62 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 19 0 (by decide)),(endpointC h 62 0 21 0 (by decide))⟩,⟨(endpointC h 62 0 22 0 (by decide)),(endpointC h 62 0 25 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 26 0 (by decide)),(endpointC h 62 0 31 0 (by decide))⟩,⟨(endpointC h 62 0 35 0 (by decide)),⟨(endpointC h 62 0 37 0 (by decide)),(endpointC h 62 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 22886203518) (leaf 23020421246)) (.fork (leaf 23691509886) (leaf 25302122622))) (.fork (.fork (leaf 25570558078) (leaf 26912735358)) (.fork (leaf 28791783550) (.fork (leaf 28926001278) (leaf 29328654462))))) (.fork (.fork (.fork (leaf 30133960830) (leaf 30670831742)) (.fork (leaf 30939267198) (.fork (leaf 31073484926) (leaf 31476138110)))) (.fork (.fork (leaf 31610355838) (leaf 32281444478)) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670)))))) :=
  ⟨⟨⟨⟨(endpointC h 62 0 41 0 (by decide)),(endpointC h 62 0 42 0 (by decide))⟩,⟨(endpointC h 62 0 47 0 (by decide)),(endpointC h 62 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 62 0 61 0 (by decide)),(endpointC h 62 0 7 1 (by decide))⟩,⟨(endpointC h 62 0 21 1 (by decide)),⟨(endpointC h 62 0 22 1 (by decide)),(endpointC h 62 0 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 62 0 31 1 (by decide)),(endpointC h 62 0 35 1 (by decide))⟩,⟨(endpointC h 62 0 37 1 (by decide)),⟨(endpointC h 62 0 38 1 (by decide)),(endpointC h 62 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 62 0 42 1 (by decide)),(endpointC h 62 0 47 1 (by decide))⟩,⟨(endpointC h 62 0 55 1 (by decide)),⟨(endpointC h 62 0 59 1 (by decide)),(endpointC h 62 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 4210947)) (.fork (leaf 4243715) (leaf 4268551))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4374787) (leaf 4399639)) (.fork (leaf 37934560485379) (leaf 643768717489364360317315907589))) (.fork (.fork (leaf 4243717) (leaf 4309253)) (.fork (leaf 4342021) (.fork (leaf 8246941245443) (leaf 21441483431939)))))) (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 13745036271623) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159))))) (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 18143619719177) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 24740152582149) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217674757)) (.fork (leaf 42334217805837) (leaf 25839664226311))) (.fork (.fork (leaf 43431850270727) (leaf 43432789811215)) (.fork (leaf 668530540958600925356459376646) (.fork (leaf 668530540958528860065840054278) (leaf 44535522664463)))))) (.fork (.fork (.fork (.fork (leaf 61028197326863) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4292879))) (.fork (.fork (leaf 79716807745551) (leaf 79716807745545)) (.fork (leaf 673482905652448238364382035976) (.fork (leaf 673482905652448238364382052360) (leaf 673482905652448238364382052364))))) (.fork (.fork (.fork (leaf 673482905652448230117843501064) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 673463561658670717739598970888))) (.fork (.fork (leaf 4227345) (leaf 4292881)) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4374801)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (leaf 46730922074117))) (.fork (.fork (leaf 46732801155093) (leaf 683387635040142859982180859908)) (.fork (leaf 31339638366229) (.fork (leaf 48933971894293) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4325653) (leaf 30238650343447)) (.fork (leaf 30238247673863) (leaf 47832447000599))) (.fork (.fork (leaf 31339772583959) (leaf 48934106112023)) (.fork (leaf 693292364427837485998026162184) (.fork (leaf 693292364427837485998026178568) (leaf 693292364427837482149534138376)))))) (.fork (.fork (.fork (.fork (leaf 693292364427837485998026178580) (leaf 693292364427729395758477246472)) (.fork (leaf 693292363247137775041065943048) (leaf 693273020434023940974270644232))) (.fork (.fork (leaf 4227353) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4374809) (leaf 85214231765019))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 4292891)) (.fork (leaf 4325659) (leaf 4342043))) (.fork (.fork (leaf 703197093815532109814848192524) (leaf 4325661)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870927) (leaf 52228882915343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 18144022437905)) (.fork (leaf 35736342749209) (leaf 53328528793625))) (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (.fork (leaf 53328528777241) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 70925010083873) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))))) (.fork (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 31339772715047)) (.fork (leaf 732911281978543932467369508872) (leaf 732911281978543932467369525256))) (.fork (.fork (leaf 732911281978543928618877485064) (leaf 732911281978507899821858521096)) (.fork (leaf 732911281978543932467369525284) (.fork (leaf 732911280207620468745741565960) (leaf 4227369))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 4374825) (leaf 737863646672391243276268879882)) (.fork (leaf 4358443) (.fork (leaf 95111044505643) (leaf 95110776053797))))) (.fork (.fork (.fork (leaf 95111849812011) (leaf 95110776053773)) (.fork (leaf 95115071037483) (leaf 95111044505637))) (.fork (.fork (leaf 95111849844781) (leaf 95111044505613)) (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621)))))) (.fork (.fork (.fork (.fork (leaf 95115071037477) (leaf 95111849811981)) (.fork (leaf 95115071037453) (leaf 742796666782183246296282071052))) (.fork (.fork (leaf 34637770711055) (leaf 96211495673895)) (.fork (leaf 747768376060085867642511212558) (.fork (leaf 747768376060085868192602570766) (leaf 747768376060085868192602603534))))) (.fork (.fork (.fork (leaf 747768376060022817247728025614) (leaf 747768376060085868192602603558)) (.fork (leaf 747768374289135386171611070478) (leaf 4292911))) (.fork (.fork (leaf 4358447) (leaf 26941189365801)) (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416605737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 26941055115281) (leaf 35737416605713)) (.fork (leaf 32439284441139) (leaf 63225610018867))) (.fork (.fork (leaf 31339772813363) (leaf 762625470141591779518863147028)) (.fork (leaf 762625470141591777869394378772) (.fork (leaf 762625470141591779518863261732) (leaf 762606125262424593148619816980))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (leaf 4358453))) (.fork (.fork (leaf 65425170161715) (leaf 30239992635415)) (.fork (leaf 65424633258023) (.fork (leaf 34638307581975) (leaf 65424633159703)))))) (.fork (.fork (.fork (.fork (leaf 767577834835439091427274178582) (leaf 35738356228151)) (.fork (leaf 66528439902263) (leaf 35737953558581))) (.fork (.fork (leaf 31339772813353) (leaf 31339772813337)) (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 31339772715033)) (.fork (leaf 66524279136297) (leaf 66524279136281))) (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 31339638497305) (leaf 66524279119913)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (.fork (leaf 66524279021593) (leaf 34638576050203)) (.fork (leaf 67624193450011) (.fork (leaf 35738222026797) (leaf 33539064504365))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 33538661785629))) (.fork (.fork (leaf 68723570810925) (leaf 35738356244535)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 34638307647519)))))) (.fork (.fork (.fork (.fork (leaf 35738356260897) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))) (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (.fork (leaf 4227393) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4358465)) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46734143692805) (leaf 55531042086981)) (.fork (leaf 46734412128261) (leaf 802244386511814693860875452420))) (.fork (.fork (leaf 802244386511814691661852196868) (leaf 44535388905541)) (.fork (leaf 51132995575877) (.fork (leaf 4227397) (leaf 4391237))))) (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 807196751205662006868798095366))) (.fork (.fork (leaf 44535523123271) (leaf 52232641437767)) (.fork (leaf 4260167) (.fork (leaf 4391239) (leaf 812149115899509319876720754696)))))) (.fork (.fork (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 812149115309177476872504115208) (leaf 4227401))) (.fork (.fork (leaf 4276553) (leaf 4342089)) (.fork (leaf 58829174317131) (.fork (leaf 817101480593356630685620125706) (leaf 44535523156043))))) (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 59928820162635) (.fork (leaf 59929625469003) (leaf 822053845287203943693542785036)))) (.fork (.fork (leaf 822053845287203942044074016780) (leaf 822053845287203943693542834188)) (.fork (leaf 822053845287149898848545570828) (.fork (leaf 822053844696854088489839919116) (leaf 822053845287203943693542834244)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53332555735117) (leaf 4227405)) (.fork (leaf 4243789) (leaf 4391245))) (.fork (.fork (leaf 52232104534087) (leaf 52232104501263)) (.fork (leaf 827006209981051255051862458382) (.fork (leaf 827006209981051255601953816590) (leaf 53332689952847))))) (.fork (.fork (.fork (leaf 44535523156041) (leaf 53331750412365)) (.fork (leaf 44535523155985) (leaf 53331750412361))) (.fork (.fork (leaf 44535523123217) (leaf 53331750412305)) (.fork (leaf 53331750395977) (.fork (leaf 44535388905489) (leaf 53331750395921)))))) (.fork (.fork (.fork (.fork (leaf 53331750363153) (leaf 831958574674831012416107118608)) (.fork (leaf 831958574674898568059919368264) (leaf 4227409))) (.fork (.fork (leaf 4292945) (leaf 4309329)) (.fork (leaf 4342097) (.fork (leaf 4391249) (leaf 50033618231379))))) (.fork (.fork (.fork (leaf 48934106603603) (leaf 841863304062557166928214507588)) (.fork (leaf 65426780905495) (leaf 846815668756404478286534066198))) (.fork (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222)) (.fork (leaf 846815668756404478836625522710) (.fork (leaf 66526426882133) (leaf 48934106603545))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287348761) (leaf 66526426882121)) (.fork (leaf 48934106505241) (leaf 66526426882073))) (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 52233044189211)) (.fork (leaf 67626206978075) (.fork (leaf 52232909840411) (leaf 67626072629275)))))) (.fork (.fork (.fork (.fork (leaf 53332555817045) (leaf 53332555817037)) (.fork (leaf 53332555767885) (leaf 68725987057749))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718491165))))) (.fork (.fork (.fork (leaf 70926889394269) (leaf 53332690034767)) (.fork (leaf 53332690001999) (leaf 53332689936415))) (.fork (.fork (leaf 52232641437727) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961))) (.fork (.fork (leaf 4325729) (leaf 4366867)) (.fork (leaf 4391265) (.fork (leaf 876496006111077417330701516834) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4391267) (leaf 64328209031237))) (.fork (.fork (leaf 881482221023039860632889884708) (leaf 4358501)) (.fork (leaf 65428391780451) (.fork (leaf 65427854876743) (leaf 65427854876711)))))) (.fork (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (leaf 59930564993069))) (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 61030076637231) (.fork (leaf 906244044492249402425136169038) (leaf 4260207))))) (.fork (.fork (.fork (leaf 4334095) (leaf 65428794531939)) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415221) (.fork (leaf 68727597867109) (leaf 68727597867093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329169461))) (.fork (.fork (leaf 70926889590901) (leaf 66528440377399)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 931005867666333555936184696888))))) (.fork (.fork (.fork (leaf 931005867666333557035696324664) (leaf 931005867408065628105368862776)) (.fork (leaf 931005867666333557036501631032) (leaf 931005867666333557036501762136))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4301323) (leaf 4358521)))))) (.fork (.fork (.fork (.fork (leaf 4391289) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 137997098901619))) (.fork (.fork (leaf 68727732002907) (leaf 68727732002875)) (.fork (leaf 137997098901611) (.fork (leaf 137997098901595) (leaf 137997098901563))))) (.fork (.fork (.fork (leaf 137996964618299) (leaf 137996964552763)) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4268551) (leaf 4292989)) (.fork (leaf 4235779) (.fork (leaf 70926889590881) (leaf 70926889590849))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889394241) (leaf 70926620958785)) (.fork (leaf 950815326183454877938036244544) (leaf 950815326183454880137596502080))) (.fork (.fork (leaf 4227457) (leaf 4292993)) (.fork (leaf 4358529) (.fork (leaf 955748349207967563039883952259) (leaf 4407683))))) (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4473219) (leaf 4505987))) (.fork (.fork (leaf 4538755) (leaf 4571523)) (.fork (leaf 77524764762243) (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)))))) (.fork (.fork (.fork (.fork (leaf 4571525) (leaf 78624276406403)) (.fork (leaf 83022322917507) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109412615250051)) (.fork (leaf 110510650499207) (.fork (leaf 110510650499205) (leaf 970605443289509498214958530568))))) (.fork (.fork (.fork (leaf 4424073) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113811198713999) (leaf 985462537371051437238592258062)) (.fork (leaf 131405532487823) (.fork (leaf 4456847) (leaf 4489615))))) (.fork (.fork (.fork (leaf 4571535) (leaf 88520417992841)) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120))) (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4571537) (leaf 117110136283269)) (.fork (leaf 1000319631452539333066965942292) (.fork (leaf 1000319630567095617528907464724) (leaf 134704470073493))))) (.fork (.fork (.fork (leaf 4473237) (leaf 1005262323854377006304043515926)) (.fork (leaf 4473239) (leaf 4522391))) (.fork (.fork (leaf 87421711769627) (leaf 1015176725534081272640691126410)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4571547) (leaf 88521223397525))) (.fork (.fork (leaf 121506840682651) (leaf 121506572230797)) (.fork (leaf 1020129090227928585098253926428) (.fork (leaf 4440477) (leaf 88521357615247))))) (.fork (.fork (.fork (leaf 105014166282395) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (.fork (leaf 106113677910161) (leaf 123705863954577)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123705863938193)))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 141302345244833) (leaf 124805644050563))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 99517413531813) (.fork (leaf 99517413499013) (leaf 125906229502117))))) (.fork (.fork (.fork (leaf 1044890913106860332580175134758) (leaf 4456871)) (.fork (leaf 4555175) (leaf 129204361732267))) (.fork (.fork (leaf 95119232573485) (leaf 130303739125805)) (.fork (leaf 97318390046765) (.fork (leaf 130304007577645) (leaf 103915460010029))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130303739076653) (leaf 103915459813421)) (.fork (leaf 130304812884013) (leaf 130303738880045))) (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4555181)) (.fork (leaf 131404458746027) (.fork (leaf 131403384971407) (leaf 131404458745999))))) (.fork (.fork (.fork (leaf 131404458745903) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 106114751783085)))))) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766673) (leaf 132504104607917))) (.fork (.fork (leaf 132503030833297) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) (.fork (.fork (.fork (leaf 136905640845493) (leaf 4473269)) (.fork (leaf 136902151184565) (.fork (leaf 1089462194798065810292098662456) (leaf 141303955857593)))) (.fork (.fork (leaf 4473273) (leaf 4555193)) (.fork (leaf 138001528610971) (.fork (leaf 138001260044443) (leaf 106115557187757))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103916399665325) (leaf 106115557138605)) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 139100905971885) (leaf 106115691405487)) (.fork (leaf 106115691307167) (.fork (leaf 1104319288879598739917588643902) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (leaf 4555199)) (.fork (leaf 106115691389089) (leaf 141300197744825))) (.fork (.fork (leaf 141300197744801) (leaf 1109271653573446052925511303232)) (.fork (leaf 1109271653573455062323789299776) (.fork (leaf 1109271653573455062324326301760) (leaf 4571585)))))) (.fork (.fork (.fork (.fork (leaf 4596271) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 1119166712108040132263515553860) (leaf 119311307448517)) (.fork (leaf 121510330736837) (leaf 4424133))) (.fork (.fork (leaf 4587973) (leaf 118211393167559)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 119311441666247))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4587975) (leaf 110514274869385)) (.fork (leaf 128107668906183) (leaf 128106595147913))) (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 128106595131529) (.fork (leaf 128107132035209) (leaf 128107668906121))))) (.fork (.fork (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520)) (.fork (leaf 1129071441200555326253214793800) (leaf 1129066605497276867736515969096))) (.fork (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4587977)))))) (.fork (.fork (.fork (.fork (leaf 120410416455883) (leaf 1134023806189564056888371396682)) (.fork (leaf 114912858317003) (leaf 4407755))) (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4538827) (leaf 4587979))))) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (leaf 1138976170440675999679115264076))) (.fork (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)) (.fork (leaf 131405666967751) (.fork (leaf 122609439695047) (leaf 131405532717255)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 131406606491851)) (.fork (leaf 122609439694991) (leaf 131405532717199))) (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143923699357457876775989264462) (leaf 1143928535577249675705230868558))))) (.fork (.fork (.fork (leaf 4407759) (leaf 114912858317001)) (.fork (leaf 123709085573325) (leaf 132505178595533))) (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 114912858284177) (leaf 132506252353743)))))) (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 120410953392339))) (.fork (.fork (leaf 133605092925651) (leaf 1153833264669796396540917596242)) (.fork (leaf 4473299) (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1158785629363652716749034913876) (leaf 123709890961621)) (.fork (leaf 135804653068487) (leaf 135804653068375))) (.fork (.fork (leaf 1163737993836125587323841855574) (leaf 1163730740281207899548793618518)) (.fork (leaf 123710025179351) (.fork (leaf 4473303) (leaf 123709622509781))))) (.fork (.fork (.fork (leaf 119311441764553) (leaf 136903762043093)) (.fork (leaf 123709622509769) (leaf 136904298930391))) (.fork (.fork (leaf 136903762043081) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 136903762026697) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (leaf 122610245001371))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 123709890977997) (.fork (leaf 139103322218715) (leaf 121510733455565))))) (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053652125))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1178595087880760525202285363292) (leaf 1178595087991454503742496538716)) (.fork (leaf 1178586625400023222798062420060) (leaf 141304224555229))) (.fork (.fork (leaf 4424157) (leaf 4489693)) (.fork (leaf 123710025195727) (.fork (leaf 123710025162959) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 1183547452574598831010953281630)) (.fork (leaf 4456927) (leaf 4538847))) (.fork (.fork (leaf 4587999) (leaf 123710025212121)) (.fork (leaf 123710025179297) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))))) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417153937504) (leaf 1188499817268455153417690808416)) (.fork (leaf 1188490447982663666200514658400) (leaf 1188499817268455153417691201632))) (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4588001)) (.fork (leaf 127008828317795) (leaf 127008828055651))) (.fork (.fork (leaf 133605898084451) (leaf 133605897822307)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4440547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4588003))) (.fork (.fork (leaf 128108474425541) (leaf 131407277777123)) (.fork (leaf 128108608643271) (.fork (leaf 135805726941411) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 132506789404873) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 136905372803273))) (.fork (.fork (leaf 132506789159081) (leaf 1208304440340565946931072008296)) (.fork (leaf 141303956250857) (.fork (leaf 4424169) (leaf 4473321)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 131407411962059)) (.fork (leaf 138004481728715) (leaf 132507057873069))) (.fork (.fork (leaf 130307900154029) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (leaf 132507192058063))) (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 1223161534422098876556561989742) (.fork (leaf 4456943) (leaf 4588015)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955196763739390064)) (.fork (leaf 1228113899115955198962762645616) (leaf 1228109365533442170262822191216))) (.fork (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496)) (.fork (leaf 4424177) (.fork (leaf 4506097) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4588017)) (.fork (leaf 138005152948451) (leaf 135805995344051))) (.fork (.fork (leaf 138005018599603) (leaf 136905641320661)) (.fork (leaf 136905641320629) (.fork (leaf 139104664576181) (leaf 139104933028053)))))) (.fork (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641074869)) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (.fork (leaf 136905775538391) (leaf 1242968575382764907675556167798)) (.fork (leaf 4473335) (.fork (leaf 136905641238745) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 1247920940039696207939779362936) (leaf 1247920940039705215139034103928)) (.fork (leaf 1247918824308831417896466317432) (leaf 1247920940039705221736103870584))) (.fork (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)) (.fork (leaf 4497955) (.fork (leaf 4588025) (leaf 139105067229403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067229371) (leaf 139105067229307)) (.fork (leaf 139105067163771) (leaf 139105067032699))) (.fork (.fork (leaf 139105066770555) (leaf 138005018534011)) (.fork (leaf 138005018271867) (.fork (leaf 1257824460501553204927940493436) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4489725)) (.fork (leaf 4522493) (leaf 4555261))) (.fork (.fork (leaf 4432411) (leaf 141304224751857)) (.fork (leaf 141304224751841) (.fork (leaf 141304224751809) (leaf 141304224686305)))))) (.fork (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250849) (leaf 141303956250817))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 1267728283084220674327277207680) (.fork (leaf 4489729) (leaf 1089541))))) (.fork (.fork (.fork (leaf 1105927) (leaf 1122313)) (.fork (leaf 1155085) (.fork (leaf 1171471) (leaf 1220629)))) (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 1400875)) (.fork (leaf 1515577) (leaf 1564735))) (.fork (.fork (leaf 1581121) (leaf 1613893)) (.fork (leaf 1630279) (.fork (leaf 1646665) (leaf 1663051))))) (.fork (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (leaf 1728595))) (.fork (.fork (leaf 1777753) (leaf 1794139)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297)))))) (.fork (.fork (.fork (.fork (leaf 1876069) (leaf 1957999)) (.fork (leaf 2007157) (leaf 2023543))) (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 99515533533201) (leaf 137998441078801))))) (.fork (.fork (.fork (leaf 138000454344751) (leaf 138003138699351)) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 14227767307))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 15033524320)) (.fork (leaf 16107044875) (leaf 16643981323))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (.fork (leaf 116557896908816) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 17046855806))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12885426211) (leaf 12886237248)))))) (.fork (.fork (.fork (.fork (leaf 14227767331) (leaf 15033720928)) (.fork (leaf 16107044899) (leaf 16107462768))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 16912769148) (.fork (leaf 17046683683) (leaf 17046986878))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 11677491246)) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 131953073193006)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 139649654702126)) (.fork (leaf 12080144436) (leaf 109963242962996))) (.fork (.fork (leaf 113261777895476) (leaf 116560312827956)) (.fork (leaf 131953475846196) (.fork (leaf 136351522422836) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 139650057355316) (leaf 12885450816)) (.fork (leaf 13087801408) (leaf 116561118134336))) (.fork (.fork (leaf 123158187999296) (leaf 131954281152576)) (.fork (leaf 136352327729216) (.fork (leaf 138551351017536) (leaf 139650862661696)))))) (.fork (.fork (.fork (.fork (leaf 13825065027) (leaf 14227767363)) (.fork (leaf 15033983072) (leaf 16107044931))) (.fork (.fork (leaf 16644595832) (leaf 16913031292)) (.fork (leaf 17046683715) (.fork (leaf 17047249022) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 131954818023496)) (.fork (leaf 136352864600136) (leaf 138551887888456))) (.fork (.fork (leaf 139651399532616) (leaf 139651667968076)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 131955220676686))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136353267253326) (leaf 138552290541646)) (.fork (leaf 139651802185806) (leaf 123159530176596))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 123159664394326))))) (.fork (.fork (.fork (leaf 131955757547606) (leaf 136353804124246)) (.fork (leaf 139652339056726) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 139653010145376)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 139654083887216)))))) (.fork (.fork (.fork (.fork (leaf 138555109113976) (leaf 139654620758136)) (.fork (leaf 139654889193596) (leaf 2236427))) (.fork (.fork (leaf 2301963) (leaf 2302091)) (.fork (leaf 2433035) (.fork (leaf 2482187) (leaf 2531339))))) (.fork (.fork (.fork (leaf 2629643) (leaf 2695179)) (.fork (leaf 2727947) (.fork (leaf 2891787) (leaf 3088395)))) (.fork (.fork (leaf 3121163) (leaf 3285131)) (.fork (leaf 3514507) (.fork (leaf 3530891) (leaf 3743883))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3940363) (leaf 3940491)) (.fork (leaf 4071563) (leaf 18858770448))) (.fork (.fork (leaf 25301221392) (leaf 30669930512)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 2236451))))) (.fork (.fork (.fork (leaf 2301987) (leaf 2433059)) (.fork (leaf 2482211) (leaf 2531363))) (.fork (.fork (leaf 2629667) (leaf 2695203)) (.fork (leaf 2727971) (.fork (leaf 2891811) (leaf 3088419)))))) (.fork (.fork (.fork (.fork (leaf 3121187) (leaf 3285155)) (.fork (leaf 3514531) (leaf 3530915))) (.fork (.fork (leaf 3743907) (leaf 3940515)) (.fork (leaf 18322145326) (.fork (leaf 18859016238) (leaf 19932758062))))) (.fork (.fork (.fork (leaf 20738064430) (leaf 22080241710)) (.fork (leaf 25301467182) (leaf 29327999022))) (.fork (.fork (leaf 32280789038) (leaf 33354530862)) (.fork (leaf 34159837230) (.fork (leaf 18322194484) (leaf 19932807220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 18322292800) (leaf 18859163712))) (.fork (.fork (leaf 19932905536) (leaf 20738211904)) (.fork (leaf 25301614656) (.fork (leaf 25570050112) (leaf 32280936512))))) (.fork (.fork (.fork (leaf 33354678336) (leaf 2236483)) (.fork (leaf 2302019) (leaf 2433091))) (.fork (.fork (leaf 2482243) (leaf 2531395)) (.fork (leaf 2629699) (.fork (leaf 2695235) (leaf 2891843)))))) (.fork (.fork (.fork (.fork (leaf 3088451) (leaf 3530947)) (.fork (leaf 3743939) (leaf 3776707))) (.fork (.fork (leaf 3940547) (leaf 4071491)) (.fork (leaf 18322358344) (.fork (leaf 18859229256) (leaf 19932971080))))) (.fork (.fork (.fork (leaf 25301680200) (leaf 28925558856)) (.fork (leaf 33354743880) (leaf 34160050248))) (.fork (.fork (leaf 19933020238) (leaf 23691116622)) (.fork (leaf 34160099406) (.fork (leaf 19933069396) (leaf 21543682132)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23691165780) (leaf 32281100372)) (.fork (leaf 33354842196) (leaf 34160148564))) (.fork (.fork (leaf 19933085782) (leaf 28925673558)) (.fork (leaf 33354858582) (.fork (leaf 18859425888) (leaf 25301876832))))) (.fork (.fork (.fork (leaf 28791537760) (leaf 31610110048)) (.fork (leaf 33891811424) (leaf 34160246880))) (.fork (.fork (leaf 18322686064) (leaf 18859556976)) (.fork (leaf 19933298800) (.fork (leaf 20335951984) (leaf 20738605168)))))) (.fork (.fork (.fork (.fork (leaf 21543911536) (leaf 23691395184)) (.fork (leaf 25302007920) (leaf 25570443376))) (.fork (.fork (leaf 26912620656) (leaf 29328539760)) (.fork (leaf 30133846128) (.fork (leaf 30670717040) (leaf 31476023408))))) (.fork (.fork (.fork (leaf 32281329776) (leaf 18322751608)) (.fork (leaf 18859622520) (leaf 19933364344))) (.fork (.fork (leaf 20336017528) (leaf 20738670712)) (.fork (leaf 21543977080) (.fork (leaf 22080847992) (leaf 28791734392))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30133911672) (leaf 32281395320)) (.fork (leaf 33355137144) (leaf 19933397116))) (.fork (.fork (leaf 21544009852) (leaf 32281428092)) (.fork (leaf 33355169916) (.fork (leaf 18322800766) (leaf 18859671678))))) (.fork (.fork (.fork (leaf 19933413502) (leaf 20201848958)) (.fork (leaf 20336066686) (leaf 20738719870))) (.fork (.fork (leaf 20872937598) (leaf 21544026238)) (.fork (leaf 22080897150) (.fork (leaf 22349332606) (leaf 22483550334)))))) (.fork (.fork (.fork (.fork (leaf 22886203518) (leaf 23020421246)) (.fork (leaf 23691509886) (leaf 25302122622))) (.fork (.fork (leaf 25570558078) (leaf 26912735358)) (.fork (leaf 28791783550) (.fork (leaf 28926001278) (leaf 29328654462))))) (.fork (.fork (.fork (leaf 30133960830) (leaf 30670831742)) (.fork (leaf 30939267198) (.fork (leaf 31073484926) (leaf 31476138110)))) (.fork (.fork (leaf 31610355838) (leaf 32281444478)) (.fork (leaf 33355186302) (.fork (leaf 33892057214) (leaf 34160492670))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [307103758846492568336764928,43893531317140859200334999466348546,186104251986542214890497126556064026628,36348583872420101510567642270797832,26611551472501694385986224773140491,186104251986542214890497141950568992780,186104251986539797038821883895200616462,204715715923834479875035254791665913873,26611551468874179003327384360587282,22717804197570936019325552790081557,2795589178279578608743152335584827031729545696354209435673,38944762041267400733681391961640988,42512821916204311943080085215842333,32886730854116157514563312765433374896712696565797,40161567950068951842328705229721643,2177945403340812686520137377560824216293420,43567269502090665129625028923592751,186104251986542214742670987781759832113,4753999269073820604872522731571,180786691055414826934773596026428461108,180786691055414826935007800800579948598,22717804196366732980586532435136568,3169205089899514502266808700985,140940972090,145237708859,24989711405599679413259709092335688,146314006606,139865002063,310722272073888647323062356,310729355623630548272943191,133428187225,140938743898,3288099321908733349556975439969,3723878398533872701730916634724,3268289863133344097525284802661,310731423911032702999990374,329668097554835392535778668967513034857,39674790119581311752153971198857325,3169281252668872079474821173358,206045106109543777467506054760994902127,25962752021863400093065534578921586,25962752094399687139706233443356787,1644360053834124851057981014944967000494199,265862232723678548598829126245079847037,25962722379003041012121119165550723,3169205088866370713557492830340,265862476172014914599720371987679809670,26936109646286007343011323707789447,186104252075671479867369263687937560712,43162096766047774152942870219264137,43242750948432238402841872903016587,180786690857339584946068513693184037004,25962722349988821341376621411569820,265862395022569459364472591800288678047,32454242362093741088905258800255138,4575694797429831507103958143141,760349891013496714025773096096321950924712764856275114,148459851947,25962682735907564155164629111148717,4437082994599965164110731022512,36348465030176330186136438178844850,760341120219373510069379499691123885335545539798700212,38944762046103104066176506045403319,149533593784,337644439194159096572332202881644892345,25962752089563983807211123655053499,22068687848796335998934887491473597,41657524977320113908159717963498964063937754140865,2795589178279578608735842149644263346977369473755260227778,3961659608259324773984574607557,32778889669979767106101143234613446,32778889669976225331238991000703175,329669314529129430118844100839923421385,2177964678688214697677821434996383518560458,370210605675735188022168430346980233419,329669314529127012267078770800868200652,44542568424457712653901311507501262,32941148910537959254101271706013912,3424329589804749168920475707445030308054542324329608958339328795054297,204715715923870748239973569215937515739,4555904682500627811459051950300,30830976061325863755319075577106655,30830976061325863755319076650914018,1137509385371621685994188157317080332076561649256304869,149534249190,364893693692595524530553202105858855144,2674044785497858175912212893934,24502874109260193320881697697501424,265862475864968302991017218532130722036,281152329958145824537613357308197146871,5031294213457524220588436394232,1644360053834124834132871930343378427252985,3486193907448872446047302979834,3723869935167475475813290905854,30506011845625926320801133582651648,24015571422417713554258430401974531,26936099741556029352577140663914759,1481004570367263352856031381048371540398344,362235237938739197499084771006273753359,32453915510862602248077773164024081,42837340469862738669863241236418838,5268800961895575607762986799384,43486615319706200879726026239840537,364229079932416571308440481596694270238,366887535923986403054248095717254959391,45110475893359959425771834543509795,45434994447018386152554990564086052,138790015269,138791981350,41944676733798531495709248820711719,139867361576,139865788714,42269195287456958222492404841287979,145238233388,145238626605,145238757678,359576781709455861038937973864737476911,359576781947169365753277156885713064240,146312368434,362235237701025692784745587985298166067,140938350900,140939399477,42593713841115384949275560861864246,142011306296,142012092729,142013403450,42918232394773811676058716882440507,143085310268,143087145277,143086883134,143085048127,43242988661935772078342186262139201,144159052098,144158789955,144159576388,147385389381,147386503494,147386044743,147384340808,147384406345,147385520458,147386372427,147387093324,147387552077,148457951566,148461097295,367552149684165356276360816226419544400,44867086978116139380684467528077649,149531693394,149534314835,370210605913448692736507613367955820884,150607008085,150605435222,150605369688,372869061667305019767976044467540922713,372869061905018524482315227488516510042,42269848960903835281478738002481499,42918886068220688735045050043634012,43243404621879115461828206064210269,42837994143311386508185462827782494,168822178868777292876783065939612930399,43163225779453746131677400647471456,45515668438861625791706024665813345,44217831937731452542039522345357666,19148456740462739700920832449974627,45110416416619516040888584421904740,19148456740462739700920826275926373,164843419934070030979772996301038031206,156867078403699560462169804471293448551,168831103921424778598484417481879261544,25963197756440607443559670334099817,26936753373896771997326899487871338,37159692081219635016118158491750763,2537314159353602726922057232732438301053292,5031294213900534324130001359213,2931508511770125558515583160686,4555910727129671834804542804335,32291636424574613711617968346075504,3169281252668872081673844429169,4437086614293784211702045217138,30830500683885788332523516058833267,3486193907448908483642562449780,3723878398533908730527935631733,3723878398533872701730916667766,3723878398533908756916214698359,5070913132336882697309108834680,3723869935610413541557664485753,3763492480381300689683561189754,3486156430305742534773857849723,3486193907448908483642564022652,3486193907448908474844321943933,4417277155518394959670354579839,3327718237245794467389037351296,2674044787859293618926168248705,216680227991626147812073671582868935042,4753961791930654664802058637699,4753999269073784576075503767940,3327718239459457803828834079109,4516285764802221305012859179398,4516285765982939033117443494279,4516285765982939033116906623368,3307908780684068547398021353865,2733473164185317259833700913546,4991683760158784831759117455755,4991683760158820860556136419724,4357848779192263241168394654093,2931567749578026538715247284622,2931509719957967308410813944207,3248480404358026903089242706320,3248480404358026903088705835409,4714380351965818014969986158994,5031297842006212819711761977747,4991675297235325671585865273748,4991683760158820886948710453653,4991683760158820886944415486358,4991683760158820886948711502231,4516285765982939033117445460376,4516266421989107470946063880601,215350837716757361801984392577199215002,3288099321908733349558586053019,3288099321908679299764377227676,4555904681762703998716461060510,4555904683533645479585176228255,215350837716757361802056450171237142944,4753999269073820613670764810657,4753999269073820613670763237794,4575714142308998702819847901603,4753999269073820613668615754148,4892646137688395506226247963045,4971874301531059630702224675238,3882421773158037992859834126759,4714380351523042100809141457320,4714346501600092891192249684393,4734189810298395324043813130666,4437086614293820249297305211307,4437086614293820249295157203372,3803107770711970567280908046765,3803107770711898492090389107118,3169281252668908119269104423343,3307908780684086572791647113648,4555904683533591429792578015665,4555904683533645479586786841010,2931567749577900431328611144116,2931567749578026538715785073077,2931567749578026538715784155574,2931567748397308810611199840695,3248461060364195340917863092664,3248480404357900795702069694905,4496476307207549781085215986106,4476666848432160529054062219707,280485769175771769356346497237945356732,41216362206317068411627154429088189,24014927634359034497631122274652606,3169272794910591342927906902463,25962722379003041012127721604518336,4555904684271605314527447880129,37321971167507623768632019378082242,220668399459958907385740074008964403651,41216391921713714539212265485668804,2931567749578026538715785073093,24015403004544226530929624579445190,4753981135186490356633856152007,28558900523671823896985485186175432,30507200268063640538086415674380745,28559851265248772581947881634042314,760336735714396183146176058533612754111600567121285579,760346967296467520820031565527300628196470016733811149,34888101768912445249870628528558542,26611551472501989533895802172477903,26611551472501989515868194491077072,36997412994932974555177245632369105,38944771949623418457329287430148562,5620457541502900817219817707998975871757128148,2896563935180329289225474785376220488995285,265862476172014914599450145013847560662,30506011845625926320801142173077975,37321971167508361692587715123876313,24015403025096113002293316307947995,34238985495089327314007140776120796,285803330275256584802972368094839116253,24487601269128945234103818266224774041730748894,108163253709872121097190598311940256327146248868321,5796875657428084449431003784232917345688172809172927061581793805472232,2341300881777022569041541946560336660697577,7239232804119049745371730425634590856876680098575943128531986326589938,2983764622806425916698300376969265524183540,265862395022569459069324686621476655606,28558900489820572638091760171454967,36997244631460116396829827500610040,37321812696675042628810070742700538,11770942771933746296432997688884831961569813430539111535103]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 4138798135285535813959573833942930096891506046828900949209391873143583312248748581644749186197165989795458222235079181362923099215281155463281198827811673486852681732139041714516339725238058754506757546039620823060573339814606070438720530113675489360069460948521034279798776311434161281098531947523105752858977294655463395717624960620570617137249252795210454823100717807525505710736041170224614736023101890761462075443060541799766154755745768912005778895706354493763965369753367711575203403030890200215963160547187187042774365478438786958226529618267986490548665639278528369039873937677594957661012286752621155177473822991828768111867686195328980022174384389418749132694416097424404247879995131615128495118666241556056748199726701063393727783278758759012552005682104721282030011728771113890973363678878273467240498831664640434906639611231891698363532716652059515038008793301110254308327403291615736160129964156416225103846672265887840013229255704726157789769572094442762079980453057053295506566363654220204572018817980554090031173491734257424026314390168333863044914953429767484193837135892379060846558790797966568159831574421175079971895991117150127229992115647424445023932340106099872265085695097015797586744231371258374060238195869332138750354883502893369728130831254750095188314438386778482799870433741137303761470408827956274434534733847471526255317834842834723329599170069774021387955373343222266651998808901926933780224602808010186199456393260044516782622572082737876745308503109532154260675544322731018035618242703856360883960603883670691987928885632345787784289724985743517387773865453628688975323624405019807363751692607430975762156788733684603730745760698446499315798507785736332981933466913218598237658384366625680301687616710403157474486991913924198506008526257475802906541812906120753310990273913025312624024214978127204217152015378996424413186143957490510264577259840929322681537409647019767094641783887900120957077351808573491441653121341160776157383498399906620887402336454408292603294383850987374064604103440436872109324918913250410866873428878460926640186921825777119113001199946394970571149837900280740191226468671458795597212685203832519548125835450840116769466397787718626167689431289957571869102839597280206995630767882192515351378826407571609458367637191585929796776864415324287897574822119233647715893762337865062788326796726961723717087982756623497303254234640823767033740799397465264614770469260736104169073354538233732673544209950616665687265634415070600360326310261228245859381179611386773268999771900597590063316652319196034579720163490456324428755994406262269656361553228706829779851852405703304030324467513688151661608139708960421884259960080509978181442259270570667324910637482363648906826372481744913081127355744786719806116959006042676034767257955180078040911166709188600917032814922793906447722781079039818634036730205710200004396439143207536406589855188528713074322196693167054638090845610364402963529450691609459853547424627715549487853564372296546060657680444780631894023979896012532723194419658434908929525875204139411484973947442322616334652746856365772080969655328042273762021189489906237729106570717446391062806920377795337569425207158051004046901474908088403467333246452002515698905129252213000654193668152199904920412401373167684518146680477079458589789589914532207397308551959197367001309951726300692531967024129854621607755430900272838957055752096449295033117024769531093672308481581438387955507390162875620088104997804141645183783616896914276702238075907735287155929531539892852555265736887570169965435900890445294382712045776227910250271269217598931065197160046220669619595881050607200279340850926377505321062318031761925860621887772704475247489029751620678631717527897846006429098545205523645333435205363347500715880418750441748287426654931656406586575121166384727739247250863979668270363066750015825441707135681812463731415265117094790731900856557154053462003315216145188671590720273490060729167601599972013946135394029589104501576370911375561175625697753710806729043947933760425678275881074666535221191823888344443515696965820533737272251137280110366815839455762576643628055719390888418451092462219511667767559472890904523358414361843075923624188382033533100409232316583522260950589851431291824432095925558935029998)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [372203474579307724337596985681841820161,3479275619725248328983523385117586881175982595,38944762012251852933385782236811782,212690516020761455292052988652118086153,26611719851690145441419647567270410,1341079759840499971006083916684386130050996685400183307,25962752094399687247816819930993164,3961659608259324773984574411277,2989209139297966947522438753201266093920782,2983764625646537728249396515536126483567120,760345506196178255317212481390793485834942721522864660,110356576607101797108096338201424233487612941472277,3054543353746787132507406677828165590520343,3424329589804553009491244873540470740817804855769896495523575317336602,38944762046103104012139907586724380,904041075565377921909525143115272847847696676619227677,25962752094399687139712835882324511,92815524264696251105940103136656757633790423011873,4728248030571272513877362856824835262816522787,204715715834672574343773432228915319333,34888101768912445249923409650324006,204715715923870747649659740058528387625,3288099320875715681430851162667,43486476661956663344217073532375596,41216391921715633288841700593537582,37322139533397595678552304642298417,37159860451945310204367207345001011,92815613478567410360157761855444102863691320332853,32453905642403350847595833979310651,265862475855098635551324661907001446973,265862476172013705378482625205320028734,37322139518890485843187749662102081,751327671079381300143742187551609514912241527158018626,4753999269073712500858944393797,180786690887019922300633359198328099399,5031294214637899650934769095241,36997412994933269703073611443835466,11329965592705742302116361449866802615818326604,341258444614200906683808091031364788934652587824747087,2931567749430452586125570871889,2373973971095984761285114265297955621311058,268524664176451282985383825773166531156,303081509101040877041981006692003091030,36348613616830967416983647238525528,24015571422418008684149211246236249,30506011845625926320820933382345307,212690516020829156466243086382749717084,6228786307182565075845311304769719412675682133601303859806,2901980534962489597410538748409165874565727,4555925234239507208155616023137,41216391921713714629284258033078882,41216391921714895220887385137386084,25962752021863252519134941309997670,329669314529129426429441249515931177576,1742442458415038590909604812374814252601967,108163253709872121097190618865302575331717933470320,2931567749430542671314674815601,2931567749430542671314674815602,28558593474646200765710439315116659,107672989922924603427946649144337168615704443799778809363174006,8632008733586200182221908076269739626214034242293094158973,40242836246231619401088478442164864,2931567750906282192812317610625,13471261792859106092296916727057369904702591618,24015403015424558925480083706876548,36348613611995263976402144514282118,329669314529122175530854708355058373256,38944762012251852897356984680977033,329669314529127008725411999445253886603,329669314647975300667699457731209990796,329669071219445975590522201567422583437,11330096293040006539402480719477573655202960014,38944762012252443247225932884710031,3248480404358008888690196353681,88431287059663199562113333663126607758584455467666,156864157617870762744337563727712850579,397739251164516792961962647,19148842992262549350840910433325720,26611551472501694385977413647635099,8438462950027488275032746026439325,1030085803425866628615685378720,11683460271360928952060639893885603,24015403025094932410672598896251557,26530045435023261973509337843339942,92816594765811295166535952710590408283449515250343,52093929536524157817515,138253991962742876746046859520825103021,760346967697946270602603762683033794519740114804871854,2337505251030925999026462626481,51025628830409587632289772642438885905248468915489325086347954,26449272401930184010181749831209651,289791500574969112473386972039515607732,289791500535351403996074101564446773942,180791640716103037802978328794078909112,269408099157023010857464874322448136472502234062623421,337644682622696886934710375181049500350,36997502145959058812132676432302783,329669314647975300667573350337057657536,186104251986539796595883853344057594562,36348583901434321181318742463746757,200727545634048443732645679314963468999,181245383063859461870383145730450198027520330601163,36997502145959059028320866741261004,22717804196362452921568692107743950,24015403000916416018380011912565455,30506011845625926572996116450415313,3169205089899388377286107468501,22068687852419423748623281525494490,22717804237470210811408947867816667,107069113233770075964654000251119853755270839671903934306423519,1644360053833817841928238240636792017687264,24016086405474498940258565040116450,372203474579310141894088338353777873636,539746387497260025930386816404320520631783422925687570998591853288,312386754247302770771063868641799508715,4437078158896686718790319641326,2700651024622568841397317967286723029668591,24014927634359181999515119844037362,186104252313358385261837534523937788659,25962752021862366931282223063634678,24015571422416532836517127920325369,353584464743682867896637870471059149562,168093117060717443690197038956795666505882535039739,24014917718748576448615305640973052,196739779833647096794409754901029819134,329668746621658105445370254809787536128,24014927625896258540359344638300930,206045106139284562441307294615890334469,252563705030939839788697532302248219398,25962752089563983933305310782460679,22717804197571231167230731606037259,309730732342969082876227689542533976844,24989711416483701102559725712347918,24015403004542750683297541253534480,1524566032273753859441949344028639831298836,354245183993957794326849152608494523158,180789044280397931634582743388680098584,186104251976621769467129513556234736410,200727545099191854217987136265122157343,24014917721167018437698118224188192,4555904683533627465186666746658,348267877318712142683245419468543038244,1377018815095212671564847581162046186099149934054970149,37322020685109933053746711951348521,289791500574969112473224703885473125169,51026487198542791141874726225649425525028707017680995911308082,186104252075673897719044521743305937716,359053624936848659371365176,41468604950067456086845,25962128092829455029901055595909951,1524566032273516139895409919962467816182592,28558900489821015504066916299674434,455767690506018993347859269,28558593473437275036170014327575367,2703702151933648721566110946120,40242836246227044608562604036068169,24015403004542750683273349849846602,26611551472500956462171267321205579,521084514452082658616742735,4268724344014864689867306308436,24015403000915973224453653729416021,22717804193947110417871014550344534,196739779833645886687998519554443842392,2931567749135250637747737105241,186104252075671479424431233136794538842,28558900489820572638091759902823259,3723874771756449886640411513693,318370714077836973693259138017022382942,2430960849251397400700777891566217050720953345262161787882689596080808205312168807,329669314608361220001169399044191556463,4991675296496897394107794232178,22068687851210498055109441380160371,2177954044864248418350395662832740449391477,7258737028256486555223204376569227172493001124298788967287,38944762012252443247195142530569081,2700651025271695116663889076865795320353658,38944762012252443193167342312887163,886076297394590633977636705971720177801356552846807934,30506011845625926320820924791427967,24015571422420665123382216477938560,24015403025095965428340726094664578,40242836246231619959596413208761220,249905249039367588420165059879319671685,329669071140206928168818579449109287814,3486190280671449630956797825928,26286993318060046896767398479762313,92814542933886252825460944645216400648388741108618,5308422302316066243667432838028,147224191945061056274343712878947441923602735651629886804479729679193649176451910375412624,329669314529122176121204561909292471185,24015403025095670316473141196264339,38944762031595994230822947792098196,24014927624687332720740317417149334,3724019843887875353464639591319,116933333969600480352173641170382078465030152786840,3169277634155644630609611985817,27748455833809861944499745350947739,30505942512520360158487805540701084,957909102869360940312429130533429382574964507863978911,3169243775968373949579543352227,329669314529127012267511116365095768997,2896650335486922270927977336381814061732774,14274088619335996136739944808491782799710491561,26611719851690145441419654010016682,329669071140206931710737561194981757870,40242806545342525758679089252144049,3169277630613869768457377846196,265865153450081387399248813215248290743,40242766921589419978316412020593593,181244044981035924937849545678570439377933604230078,265862475835275876673440246468148990912,26611551471292030678585444024488897,24015403025097441221909818387502019,3723874771756197643273661879238,354244615838900884223001227105633670087,5797046794722860128326353770939874973328542862633225148048680883327944,64284780507387867508152028494272090221983670916848155053265868,923208409788094064445799510613870426216897841039440450599480988625,4753999269073820598275452965843,3486193907448872446047034545109,351586728002387962581041538487933834199,25962128094038380849515685307487192,25962128094038233131441306458690522,38944762046103104066176495039058910,30505942510100884917547477791118304,13247470273136470256880532799456103688979977194,180786691055414826935007816193742738411,218001829662727834746766376423557010412,42269383506330724898931301593289712,1005799587227802531683960924766967008064160680210863089,136649413618,37321971167507623768772767603921907,1436889230426796463632891239348912034877925350083236855,3005542694289365978359956351844898689717241,26936109651121710621469832621757436,13536521233394418216491072895223402778407764811940005614590,4753995645838190642141626110975]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 18994366248397793942570465385821849982649809635450970455941664090310826024275532686782046316509818992324329931686581310707473829069435072003809789891429199929334988570045201964641204843265170807393942212972318145439291990867961555393869162948993945573163071189374451105361335429500724783927938839908477488107308664013564048220354783031095554172272046419600970685072328003184919655707280037814861457593395745579230986025627370755437238401516237795347105792289666076222874540392677433607878194738901819068253163875133942207651554883745548238415664180365651054773127463236191302963172997324717047189983791777204724717195760782203778035949483026103690585053018948633121255770771139930978498329831226288738493019463710084580691482831139369734439385885080755483458577269605695836677549114476309703502718349736012202692314256668008127957797545881639914980488019928233131091328232512653530779393789502051635733323655098946959498146372958767883329350396524710910601496793711119244724935343126174325851965051421344243512470705090140084397272329376084910250962838810377699601211941534972773243100907887097461084184287101432123659134469711046537001725464106952496737406627218688249389173582878252112878776034383970559996370708635439207998847832327620281382949268510884203628305141711375218508688870762530807305164945007686144722344808837121566313296784509337723010444755596838525796277401634546519106968412187872216266044563234975180396824514746018203476400162332777897137162551000231498894484950527112434420136321805760848514101206657200292089154933188460193952889113024916342660005623544837673746133212564410027462094439728981741086241161995251707495300407954691894265628764148910329320820113673008234919815372794459503093325428687377632852787745587220335234439448743374297614152364865557989522827946846293098537424600774622500821679161941557400019007696874693042471407210615386693555416202886158590621496645782023736173779032994802778444461953396914049227092223226671945119022206726090605572242185018582938260932563024282402667201292231212283875949366738009525579050053672321336905335924009157394423801039890575233556658852161672948668771192852839538414253806676621225133691431089806479089911622883312533435613936399798310137307917520042144743477222646995828551903436223742559761145795085300795248980224181089701625292862542429374496986920608691353163421642893786729594121594783314473174317562567080648255584375770549939243822794883814108950763751617188488216354308781353962116935964069562088344661542357122249449962512574401179722500767153037170847348961229511400256552593400991708748953250078161149699857163277086425488270384125736703121141672953587376957291360827764129376601842118214080616213358565746871007461135616432767763187408595044963530453637266090918135010551358188564347857397119332693896963155996134538547907896788553876821507182505478365219046766995915026035011921600060306629826952978172609066943055822923900418275326644392547315681057027872427722957111615787474605977345004864793771120414438203615814795262708372972168010228642946009182976772640196638578061005729661040802019070822082501298021105762715964755462748678109051584830566880671894751464966299787966138875479639612881933877808477999714256380159473081261461575093954686951967496472523299323423329427347746249897703704470813694699546702073441933577999498357205863227353957702943081914552735696039491223453628479877338460416637124017567155965922845244566324653483351676713278028962705068594817569346994748074403794956509657490764056848686564235695793889169601223868104885180040365349734806324206605281675981703588382259005503585525681742571443449479752532221543047240983497099027337002580959583291829966595649123007797002892666552239950428109052252763027482818786512286201152455664282096467717642277507520798763470886504967716726641964773908807152449276139566685091296810269160426329368927757569656046163500741312529554)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [200732819238884918937041060379077350403,4536115777825355249546074100741,37159692092101738334143883918808070,19148456740462739592814643741037575,1426203646406363384273394832392,21905774902143333542426947486848009,21905774882800077508576728058008586,24016086405474351366305971874010126,3169281252668745956693143196687,3723874771756449871246443418640,3486193907448854431648526537746,5229169955971864506967905408021,5556111869978225804651614344214,5278658539781617894542712935448,24015403015424558907461287150883865,92815791955315706860669404624393701683093110199323,2931508511032147689380639904796,3723874771756197669658719720477,40242766921589124632237455900677150,24015403025097441167866622859056159,24015403025097441167866622859056160,92815613549351460159653088423135823519259230671905,1742442458415038590910637794005344580047907,41657524977319446616675792362226858838780171883557,760349891013496713360023352633017666443799748428108838,1652315302430981793917121879517798382528120207743849514,163706025371154781616953599482190788302644208735275,110356576607101797108096330946540970069349691233324,116932263533857536659232071598319016421005533418541,112692759038186976157081186305158818958779754252025966721766446,7847263245530745545428714415804698512982947143560659735601,48552154674371923907636,43829788191502278693941,55635704398676391728182,330041766593454182076879927,26773830569670458164952863059579960,4728297049178066305686955455784187424462181433,1604372926958157698836743419768482128931013011853153340,107872386159347065404812297706829627713147262336835170689193022,707647313808942886758588106803519180170626963419207819733783548991,4753999269073820613670762746945,37159692092102476203906832300872771,28558593473437274946095822220039237,108524213413721982187621044777635611778373124199501,36348613582981044467807019990553678,24097958833301447425773591923266641,388070205934956382462776404,26611551472500956498200064340235349,30506011840789337598651277476893785,307104498373771494882153564,186104251986503528821133269484504781917,186104252313359593744520944820638880863,26611551490636024402067829469484131,43242770778445114142980012639425636,25962752021863399894898354881598565,122778269925268863730902738883275895556554373731432,4753995644657599039016400852077,307102727558389216710104174,25962752089563983933311912147686514,307098004867506436405859443,307098595055344753263907956,307092691088311704374088821,2613538739745662274538548713157635013481591,307102727270154442511881338,307100366303112178082124923,307099775971259828217975932,307100366302975838640280701,307099775863050291858773118,307104498373648349579842687,307104498445846681106125952,307100366303098983942591617,307100366086776668247430274,307102727774482833986688131,307104498661913910103643268,307102727270018103070037125,307102727270141248372348038,307100366086899813549741191,307098004759420045348967560,307099480607159876518810763,4714380351523042100796253967500,4714346501600092891179362194573,307092691304484486487872655,307102137334557287205180561,307102137442643678262072466,36672854840491326939714692990801043,307096824095715345620669588,2700649695394632506612532377560599725741205,17841979199965359313391569678112362259917837463,2177975979803427210865569337747048438961304,2613538739745701888620248441083411248321689,319035328422428814844518722590063596704,2765985240126282343222758769305511493244066,337644520363417635294140503757097931939,2177975977045039327527820152583231652762788,8632008733588430256761035918127953055049999841281783895205,2700651025677343308732789910227289700177062,22123733202348796325780761777142902551640151207,22123733202348796385180122998088092421653402792,168831104307700759727837183830066074793,12132988410529487845262913324741374078703899819,92815524346369336078631532366491218702825454736557,2700651025677343271256385154482122902607023,2613538739745701888620247702460087010727090,17841979203953043300746317296931891835472057524,17841979226549919229089887136296611860237915317,337644520363411592435929861687341356214,2613537409462743494864913507544896819827895,319035328382805062181045809542007755960,2613538739745701907964389990706762773566649,13069576964274287034289060568319288050555597470766064571578,329668746621658110020739245842059760828,38944732321035051453756143542736061,324351753429644611130101180044647077055,12533438077971378875272421178090791512704128195,3054543355694136167962090991794786087670981,1056647056424359669551498433697818106935062987899245769,25962752089563983915312908680467658,329669071140206931710737556789419054283,30830500683885788332490530710000844,26936278024267008336379222115620045,4516285765540217175348414256335,24015403004543193477223899436586193,116933333969616434252208668891460359412122296521944,23728934877907250036687133182407866278515840218,26106807019943645715778722441651042923598493496421440140258343926736078502263110341853,13247470295068732187331644702368920183605662943,7847263242607742227210763747446380634049648053007063192804,22123733202348796325721523968755524794784814310,22123733202348796325751747114245890524152468711,4516285765835365080527230211305,353584464634741726735062828236680893676,329669071140206931710863664183571387629,32454083870705731396463146419361008,26611551483382469574447648922146033,34753566388147133282486391280027468435650274914403464480134390,1530005232583052626827539876662878144664825,40891873363220765539926882532463867,59460950016292130455031096337237048211141885675867758863160575,17841979199965359313391569678220470654631023873,1524566032273446814043693823226691079902468,2700649696043699287016580255654956723737863,329668746621656897552262067939249231113,265863855375867962913309200400767259914,337644520363417637064811762051101103372,12177148849113675749581782675576498405100328207,22717893406630182542727815610242320,138253991913213185178547718289151759635,90623896349364125225806625268993994627134919021851,28558870808275177769400370908370204,1922051727291380289608230757603231918036261,26611551472500808888218682208195879,186104251986525289929022537142123074856,6228819238102832830536411898198665575206750208203872376105,16815850884294704494298742446924382992527889713,156867321842132405853503949265734341939,168829806045311986642802978378218902836,20609265639590651898085404767032629,20609265654098647177176492921984310,20609265654098647285262883978876215,20609265660144014235084579724989752,20609315163236851997049376003724601,20609265645636166547960479755932986,168831104238376108968440537444916794683,1436881192078430246597674869455072546332873485742150972,20609434005480475819603176643237181,168832483491746767561028375376466154814,168832483372904524527501631934532293951,1370957967671386056936131691269840238911890657045255488,1370957967805201417163056900149885376535218642663904578,168831509886574236076400662001811330371,168831104238376118413894083522633012548,13247470271141654707542183709920043630497731914,110282352079558660798148320070601124607288627444309111663400268,24799811725169377294695226295236973199939212622,196739779833645886687998519554444137807,421300192867089358820026939442735044227398416965033707436891313492,3451291179967367693898482076328783856713139135974945533505955250443611,1486468365370321746775119793369729260950876,2332272365078760568650063032623286636505284394936688860052414529639779,39025871835158922066182000131118438,168831104238376111624879770450149119336,11330003714300209664983233644919102071732835692,1350355419900505860609020726797786193073517,22798458424696872999016818652255603,1154338818361708337855854922290332745373047,319035490691580148676971155506516596090,168830211743020449517901954486183040380,17971703118293585849656297117527537207591327932187401262053686968690772102476491494782,16815703876996580739945405455302284090326226304,1481023850745009956058883831352976476476801,168829806045311983838897879174367057286,1383053771122908542917751762244712368838024,2765985240126282314206768085022545616967049,9456343611320067686681428618134134549719324046,20445897042735962354718315838477711,168831104119526621087579889357268850065,18175237847540638669209475918534034,24989711411647997950219589423764885,25151990495518135063633940775212438,886073374391272427328570684649744656301828423364941208,303084592096632528441080108256342709657,30506011840787713978833449515783578,19472895988577214853231109479110044,16227710442316818661999646230484382,1383022527611693783589144779285969972532639,330333765663494901086467631443662640545,20121933105565474863714454917911970,26505038244037629411324948559545402427540708038050593918657091619359135142,108528628961250020844504315131020617947754912650664,760336734777601525342661610182426890337680450474513835,5051644133873924429235392873572584734451756829772009969072,449627023222277839616279688057037259471962544325267427408663168715916686431680,11181847812394293843121745097307225651888863601349279258050,204720584246881338859006714030102189507,186104251976636276576748716324217427396,1782784784843392458291260724678,2941563158437869562961677030857,204721233283988656893051901059554645450,20608710943309769645166087969215948,11330003718288299300530054297039002199210202577,30506011845625926320794537317668306,11330003710312931325820559059616159835380520403,1383058424394796122671637311369066266924501,170161792686515289028049539732460672471,22717804237470505995342924239607256,2297891170954439507351533884891,11419364614029941524328427090726608013273470429,20609265654098498594386786967000542,890309567208078544547871407733246508538740240399783704238105204199,44715231907040337171944,1524624528528546608330821050377147039094249,1436808116996716155927594369992978168182640068677473771,168829156215831155805727893340061210093,1383022527611693783589144779285969972532718,20609027921241969256234967634843119,38944762012251705233330202360157680,11329943828590666242802180619480617144430401012,2967431069356430607916821999639954528278005,10036516941961326935191325328380386190190745084,63583037880699059204682105051665875594460382303742,2613538739745424575543158088905566336718335]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4727714723192388547240245876717961641729251328555261071609751957193037582597380023491822587401674102850686676674840550320436447937865196198291488674383307555411086377365223338333981718810815639982713329242483291451723317774184618847835677868192489160500273814995827251733026541549228479280599188552114263169862969303222225573057706221851248232984289398641252351214281049293269563376629067737319866224932939285984628219353580021331476694323236223145779677506743295762078377813417066665837032534181206965246195310870596545665802401674052656837984003952166483465874841659387759516655294191970801014276675222522404825375145563808238295502865345064115606714265489079589412132637768681878490415114017147059045241443821430971914961975997950677240661143176417790847947893820923287244759708830102779030747536987047849544689515364662474889184481174320293280214144125240772340071153820748013716307484633904870250275680229082190660531154614482300892156733467405378141048300639127716991126644597932188459595316220874991550891442330257442112526945822868160712679103477837926746404104705163715535530706209937507648400112701093887280848326829084164431442823019390866117703017649166008543935333889868862564227276568592445870330480259622700063450514627485157668613791436112954451235177340724323324329255771820767636043937083314289096839169302949642491846277883931080578311171224745715020917991468995567614638518803040156148976918176710109754258029362125109611481204670762768590138919449066430960483431226128586124376358875974936156934532121940575272535542772840199242141292240867459557586720389169399665895782715550259386021588416199626006543450065642522258706372458812740387622621620030985937187229456690076789298750426729832598582507252932399094137198845617006841730118113341217802917239269455776150959190536212364353936062517901415232030120439521452291400600904133951009093817650396078359081478405333598081267217885093920885628593388087514305482873686989972860686340357756586632864230707027735438862115153126000870701579904245341712582242888912564676763540874280990388610884065057726636649008567169877953102387201926022699014286508085158694831887934012209877753545199232118275562745384792192357896478640504755451699878373178776317749091866010073734898977438748935447665900724948044016493086077178631964188407600385138155144615904301016877487819222900333169404263585568240419901393626098929702949733122594957019393062561441664386448214487668393541961215605954923642386979559128084157603286639211155337949075993191018503105100869578087540512848646916831483913845922243743015084952774518308599421642619021500393751038068028600081002883996807605261315290044269268548793864240732278405325590667876768115803566549399012969885366821282476074527153400920560143866714178238897890292259428706870643292815694448570738116740180146189801588116411933231144991033056776098399390515445503092644778849389847168529638926168508102100468515948586305276650292121662641654844745982721048119196629963812781874885150860233990713962075763824639230733280762771992184287196906692828989964468309382971808487081868569324581179182545573893014703586998177915089143045783001840201602559552356446811922077675436436758517590070776649876277477672362996064918869726312882706013199241610026922874721750371930579375296277849713750757523692030371631290050844335176026922487374163182462141840602591127640206396590230026969075732273818798171537085502823186320082171785788473280749265649188100947465831031774726308288072242220627467758703232844653118997922255937325896731987329478601556282529031083438434317028362467430656397588148145949721450013327719648555516652561722923662274447347812735329135071621418458988173962570946934221170498013395237900810993145723840419040638943687782653786550478951344200215666136439492128871939766360178511189232611450004963874984790368425472778419671561968524275370448344629446898827245973874385654200633713235948016007890698006671305355086394041425692369721374317874904506502957317909960571040948022736596601921459698882306261914406373064345144094)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1225160759354395300949226994085369251141123,319035490691580148381606974190956975620,119640661855513133598888466599236900357,17201266103293869729780190409168391,1383048451938830025917560530346287747864072,96422560517628712954709602164673248939710770736339518772254219,915002580665220243423894034934439027380830796692867135428943549966,140912772126181487123359212096377624079,1655307726364301888928765821203165400839476878225315344,38944762012252443265240331392652817,3676109381334673276960755665007519335493613086533974580627876537527707463459444255,168829319247582568942566453141567706658,2613538739745701907964389972692364264085029,11770930725506812855899134660351713696553201070759673763369,904041075565377921906117698301859367216473538402981418,22123733202348796325780764285900096576139171371,11419364603395549204921783717987364442459477548,3054543357803506748607534717844482313623088,2618983257616228930103159028334620616037939,12971802582564978931135373705636804129161388367389802108472,20122250090754181502035651380155965,1154366074108122982819860403754206856255041,22717804193944601282339434295203397,14605058252898962407063339382904418,246084694667540952904499677078064166719682851509216449823636855892027046467239,13247796986746930889905691412542112519619188392,8544983073848804003109147253820612688424268166104315415767421511499972504254293838671842910508824,3451291171730534965244372128260240207484298527218731212101801694467872,6866406190596648281700503618008618622245461514903246477092,122494518703159662662106977811444985142756525640509391840606364753396366907793741599117365813104973635,11419364616688397515918810575467679625897187141,23413055893845921462163602262684714273152214822280655463333951944479840123,1393965406985512282702061041808989382645630,122494518703169112471457902559811973763373190816226381317670751700994341534419262489068248055878358923,186104251976621769466913340774120953740,126333763017386641724438640144263814379689516363478052894294854174021833190428057767352217,4242378709491107439495535865419459602814049548244502026233,551684606739127766995510436227668091819473266775406783146329852232417494898590852686403413106518302963911312999028735]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 909492528252348308534410605221508413708417590708132090844322266934056346762114409821346406232295436164367341614089790748450443159051203022098745490903587547838584861357381231385325119456772891443896469306464861315637183853367640921848283377908694238344902886243542891490081209242017724516403310537266664629388270567960235051303431072706120505407603342860420982879080243411742702794524991994298592555537416040347322503657129767571366072855983374619160098570664920788879231482760321594188625233693654188906744760344795029273787005059872501419930517938289640446072936436881929471749708579246637987357149261685210684678417359623605046992569330765070902616229272849265945713083818692133354145927667383262203213251267873076873594020311975786206402794143334911128348691319215719607327867263373106428274123562282897330334073628199989250764786751609653866773512680154058247657293706609612880478711117529210743291535320947162133107834882968585305384139533947315784618990500776258687543129511334160926043713923945192427711593331782083675080345701381753122507258959377219434222380868302560851346595828937805056267446884452218587677968238517281364081085065860965798786952441402115382101373410214696434072595599700595357982299144159486282113113607302868507717772420960489222962524805818042527643145848227642393950739325413431454991466068025615789908120621601313555564044097506496905561510290795523859637837984600912104942147703837212049411352728111792313150480259669836565813748052557424017770319604399882074099063374938270648248538077374437105484192936773298351193260623796746904343076961253380669390183351765567030688820624627762238163326575314039584359507197464083227795908645431323019077436687329024355161604463462381072628850758155995955850455353549845634585479385382599035765275259587848525042925008976613539837922406966142675309633190685063691228340950414873561189416875354364431643773407523134778488871263366938951285232498101362476374605931342922572312633552845651466392679769481631160741103748620502719920273935936966020563181614448981382878112184855157000543587732955654888931411448867211904582738142386400750918160505390119821461014733276400999199971364676375858032915794454679328099311051609241510218599051466675023933635581066795120708412517646790332395055804076727011461755217738690753986688412275565869996181324298324080896041053390269098404265934651031558172140909822522432930174058950450584809130038338837154491895790755255966240932920719896993080990835240270938687490338938697306811973719680198760983806203903380640600633267516299464689866596932632713954402416282296230702593329984105990471578314032696179447695241927535053014016798384230627000700710031934461098289584727068228672492478862500519876397407204386283855638838937973551620113140996677403580337656586005712232173168432912119225461373331056665676214621477507924617757919334563057837841362863096848002705188690019851364408623112838447553955462752194010020678072424402)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [8478115310994897246853092858188682980042190070105493481518334263997618557142217735005338586945560,45600675622578395650076,1383057094192898005207434021762363069700126,107872582255899571949907744684937721758330525281917259015624738,11419364608712461544618399750821120316046448769,16815703850408126591699666562095602023713052826,20446451664059604868956127637313732,168832402233265864471984451480504277263,341258444614200906684619427034428554374291904668997904,3723878398533656491556548155667,36348544258338844324355649970379028,37930559479656249563414,37970849813664483375029323817425201,4753999269073784573876480514389,310731423478581585656682839,108163253709872121097180694791625973284947055876443,108163253709872121097180715344840718336929064065372,69453588510927458608751625454188398403803472464101892846370084599724394398244915501290006925476469085,38133366582022163029149297513437534,22123722309989984618660947636018271381264669023,289791500822561956476607513468725762400,329669071140211768447159828212205754721,285803573664171828623017455461854550370,7258416750035660559376935191198628066203885621645651581299,107677697782156332955455546982673157297491663838976164132886904,3479275619725654016804185228305548730739825017,20609394405902195605414496171596154,47371563053654512605563,1383066401060845061311529570453636579203452,25962128094038233149460105430833533,108163253709872121097180705671958349816611776010623,1685199085051895914015898220603048354278323534860921597487499572255113,285800165773683075890510620397005117835,14274088619337943634302816026735542658883164556,1350355420549701483490924201302729058457999,11330128961475728639852222330220116952561883537,11330014615965239826388342536995014070739835283,2706095543547919841230939684637660863142294,30505942510100884899528681235126679,284701216440251446213998946518553788934438588760510217777628584347,20609315177740862779378760917064094,2613537410436457623045997459074171646908831,374189365104777905589210038617256006048644514963364256,310731423766882330552965539,170161792617179764134004068085670484389,3424301612812163535502388789992385254108296807989143373812987697961383,96422511390956380576578630703610777637170887360361627425085872,17841979199966738517244617991701190673005287857,59747663663664798018727646931464782674150501615252645571014017813446007221,24621405751618486074931022498574361195305703862,1132574708316795968929658889488231364565432,25962722379003040868005932969007546,6228582750326807577542137670481240178711896841338178607555,159517501897453097896885473851262933464,48212383706482122600073030896266827188018997224307391591455193,409777442361104982147935406751097296669606935054147141225815316956,28272977234382093795825212950632745811562117817431950099887630898681715169,3451291181372629196250819637957930653602182767072525781498427370674661,15543233664811110815869695513335701182950403782344554046941354353568565200485238282727,6277862079065330840398430073257449995102807781480298486251,13448024903741085589769499483180661026179286743562044724961261384308177428113109706193631912266204047808674059246897321497045002560313840,568963797281905065373468582008363243924107948985312689951943382777319683077712065337593643942255983172095]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 200632055641173867643808936242090556553417760190272601051205417040861471900451458675410335236567793115582516397082981469844860700151868654861180082694381581180887223931458116720474299336378575288576857983339687705762405346685779418701288015131230108982420684389659069755832219481810923876454540502433210244940715662025339291828397926453017807929269788831701855059576216830355891103581813952014201900160773558060330710221671881882504011168608717753574224968892995327396533121872240849436035078091484610830407496781761251138035422320985098090092201578807068200934778792050630896012886958950801312740992437460381009038064480528089364820571860818685590213921590931848404916378891122058066520304234183057713818577182636344847097146932787279176645872659307272412076176091521900276230743987772759370951264814136730480594544184900552666747535912493844291883240452929678577196915754675628721574107556288167076000346029022586140712443532516533594256192655273772410285039843506725314126830174305605855133693504084590919778876019217041529744821465901558373102949325170387892798984049850797404189843789067689842230487340232672868975232253804159850891215207831141160662571655815882686824308354131212419473375202261250583718597040142201495557174895115971207423365333721293153128551720412550214055979641102943553792243556288926334904226988830935923635129139256490447266842906707436680329670889449131699672287721719754101336056714962629948538125185728745966834152463931477378971863064748006556783312485695921616850776698758513321747818793484185685355502645528394597186448777593164746883331201586075243037527810231220028630517190160768975553587509847013252952935727045814891299886432497748720519076702281843540603744828970633594339689360424614447080441466329841818533633595345659586263548110926005470294437632521534776480081050863888592381782805502479816383717517774487776799444665102691716733713318792095572656812191923315376479274716432359306044475086257950028642314746649166926117631318704844565578322103178709796675752075160801245573509965569326797851072066310424547431084340779857483530274288513453299380547936490818642271881522146442376119091420611826165364414550695114065334508493418638919965910474606423614450596692891459226153471133210615086528342002130957062911583623285515179138208860032238395474004073024293242417837302437485079166695500355615278434075228688480536557135757756046509397010995118957415104227350556730637493667928787844781970127423160959815074600673993239656864355234156805954280117996754191013391259438325320929142075879056256993159099658393102055543767608671414712901064478133387353554886151298463055819680909618801542992987167869642027262807984205686643245567325526424034527395104041998999265479594439132805248606130458942023488003295399254817952582918419510719034685353755800639166428956807145714706922513899067827754448504632114337602836951381624228734292971738936772141081980895273935113467625728883405563563989238254232797117400023779048006921945407462259506237310725726716868688671926715978435787874333926072519847626640959349504008105847760725805226629309610514429891688794100)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [310731423478434250561690145,20771703216049016381285228809165355,1640341949598033443046360088516150662718200128985242212,170161792686515288584823278805165939309,186104251986539797038605711113086737012,700482399175885653210298252422379993181732085902187135,290168320413929205233293961,1268713578357651898999940652354474504657554,8478221253777267346904676014821929859439666364991382715379318463594943340560130833970757288172179,11330156178748170341701624754972595948974644005,69453588535388801925472239014692697914548849838739329867360621967213623151739301656324144570870897503,39025871806137618413308248242199393,4660951425692861453471444813010214686805690254267342248022142792154028023487455978483511354289126243840400239,146525977127231042538583808618966706179886974868340,6228684525283129231794944578135358731617441983559945952119,2052652361666616801837239256099342342265742,168830779769297740889907948998577494932,205712778838913311648423129355998101982504283548446366685403913113,5392407333373128402999668197556296151407946487435883495159786832927645,69453588510943374409525931647160403030709511087977157412138731576937216088269321457695659689326517218,32535490875400790880889002970848229,69453588510943374105843105912758641284761251898840276293234722193721511661476683640872544989356334068,5659071313056726954895718480540071016583705425641220361978257523996062464807760043792327905391479477805332804419088129013,96422511411911756205030978874748227827856330519447143688182782,8807603649198956252706227304683651171448403050436550551842943872415607180063500133558646321947631791628196863]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2404095853216750419414353440630547005701995099486101084851523454095842701622708336334497699068199252255071648828253994093517730190065124356430444682044262895465591644414631307226472714003541241693436594584158246938427308772984188990567691853197413355159596012193093878494232892722634254780660816302815631224706638563885496617549911989360834119907769845789515183912136999103451463276184032825192740888162385338641017891881777769917594553256000248019906029174411673642714918032538556631237175089257181643629580608527814547889378674407936039866947124646117611422310936234127376209731692283332367973986796799994657158677037241880679736263000900278254959518518665530614066978886188584700987530258991620882172166321352573866481552716223483938556701521480541335340279695241941072683518622340035514983907885617873844332322780861077718446371107397877466460736853884853476252191105960661661482688278359169585877457285015685965584766577706280429282155898404588410366805845289942991192394711023071285311475470104648892682480956500496990843086092923587702917105872781435439794822147096710603141447722283933450251200145706391207923833196901155348781194449246589902083642897173702908361026706040909980033296360239966995839633876187572114701525551863549110616314771708316476713218347804588222839705941298262186486817815832233966615689991026134036474868570235602188512693338779282423213385831899093365810104332137574130280725980218610789769582633845767251970036821150997187674147680140157554800852719181379777175671331342246097095127404620128773379295528609195950170327559080781332999176571433292454758810222738127145731189751994231897337122099309780414336105127743679674993843982445903475385544416785680088563779758416949414452504286618935761916735402997512752368124508621324032671392946919655244998095178520971487490703547919843322369950939665687389815328669585216750668748803782888255350034969388884788381709859959303236981830756684237348924544947020329706464452420926240352063777664942963210652223784909752272475140963102473395993203195697587898814858994358530496087340963262374694742189300225227988351268430902283142051605658191610754894665350282621467366753257736117308141461706318540020013982143566489858380469115203804045388320082734552810686143985442502136801276912629875283835961656843252972644609747950562727786894440366669272242286733115714539952796995119207484535334870089622479834859375405278358133022565848251887421102132435050750246035054579524115051520659690766088546675105711108773388219924142549969335293331994071059599857967028651666991654833769614138825357760567257241078125241000965529875874096355251125568280702475150971867229966748973072359948978565066731822622542856306598627502288732135436008610398458597899704084297519628809960911726667602679146696538684072207996419318377798392768549526608765111994579608661330599587182711248350630534435166088264623171854784091564116846327093084013209455032252187686757469930383558780192222137795365319699103955539953076613260655986997461420703752065965814192485818498889598530777540366)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [92003431811155640664715240888371428089943876652014022062120128,186104251976636276724574855098521623766,1034939117892732830432699708830693979334253846091632191736023458645858769812240476841565068587,310731423982984743922179372,22123722312648440610230779381825885501825359149,212690515951475500046591039888205815086,13462201182318839661447624823356402590532225710958471486769,13167656678890239139108759512824135390689579517708918168884,337644682632602820524849223268886256949,20609424076561650341240891413372216,22123722312648440857828461301790004129223286075,25111423198109535113332885581654124277511383157483258131881280,1529978646076055321957495859084146369469763,552514816676287322310942024,2700651025677343301479234992539514651942219,186768216868048416360783676347496111436,2052698223926763349978175140136191564815693,36348613582981044467807019185249615,3486190284213278512113425325392,4753999269073694484289868012881,34888131550802225155689387042217298,25962128094038233131441308874841427,25962752089563983933305315077922132,3723878398533656487157964774741,886037200932087470627067274175925021106451420717096278,10794834846150292915297037800674564365531323735,112692759038186976157081186305158918002445377819750362874649944,13203522181380874157370691610346478247218814297,85508105368150104151647735891403807691071281012059,110356576607101797107680383093341082296983585299804,581530805432814117352054109,2060145019191591904061881326942,2060145019929749903983484869983,4415972265571236923769334239126186433024466272,296748150543383471765231676216579229824335124342558219860532805432042361822561,14604483842678171126063670352780644,4421878881678366561323925612962742702193758389076683844097415449943400,307095494705147545383902569,348930787247542048227791371861170953578,220660610242190475263288186026712243563,426761587546799704031468910,539746387153924150805006531880291308184850249113023757987965148530,12533438077971378964404104006638171305441074548,38944762031595994212804151236107637,36663613475681846271812945831373013539505639246025000904132392460279192951,980554908393378670689491459450,329669071140206931710287196826682006908,1640342681017814567446973799426087845878726476806692226,341258444614200913996833975057638725687079334980984195,8762912169371864912962428359253381,92810974248347523759699649386025763366454081723783,4516285765835365080511121890696,1365044000939076516165605926771487138382354615026228617,8032388858218151860399957738626444,30505942510100884899464909291298189,11419293812695958807772810829384171085278649746,1154293620390724185637684026407258857512339,36541956938209240966662420811063165305217582472596,37484279964356260222626800415055254,180781498580257865092398186884493483415,36348613582981044413735236354481561,11329992833241945787864406443752662893932256666,4753995642296361760984998616475,26936278010966315509361283783073181,32291636445128713828308099138690462,200727544861498903604052904536343158176,3765081127681526745550116867215322469354329803763808600678583474712916555223932332,20609434019986847785215778357648815,3228691499240032483407235751346,30506011845625926320794541882088883,20892646864586795759316194190902671780450075600534528195665335,3169277634155644667994081369530,92816594765811295166535952711033166170015563455931,30921872737681517312216408271469517117265674722441001374629289798364405182,22068687872975442687037827812203969,3486193907448908474843516640707,17841979215916095262810560152958046983281974725,41657524960963959850114272443703956408225908235718,460771810030783783324746473419504445033087859854243624913146584522,168831104367136389608814541307518524876,2482868979834847243853173791241119096774093,3288099321908715335158465961423,307102726693618923415805392,26936109663210968817620531005496785,28558870808275177769406969051880914,3169277634155644630605316529619,22717804196364962093129069918723540,9318333237989305556974133007943744104611966736150253968855,1383067728422789796937800692584032127327705,40242806535669791162333526314458586,27748455833808976500777612638625244,3169243775968500065764688535006,180786690857339587454879779502661606881,3307908780684068553995091123682,886076296457610854591474266620995750680475244135980515,233951997744305304630768492431111200228,278644593320595867425281739901218278747926050733860478624069801983688388484582,3387302585072822131430645243369,168832483491704447630223483591402364395,196739779833703916455541632659324411372,24015403058946036005554925626203629,36348613544294680118145767288315374,6228714456837107865269747637016465564605525986262002900463,25962752060549764190503218990456305,92814275324939882773936449794468342029440641867251,4991683760158820860556136324597,28502225811452361162832354720013255841776448675319,26936753373896624423361110571654649,26936753373896624423361109497650683,186104982787113248973522363800510275069,1383064404947162006199666794840146907110910,206045106109547405130408614186577501695]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 125455317752471758317604761494326736230303835263272498778212082025205092974339839608254394378324176097622909610934020031224478539533906527615929798894345269575358254127958792106654064431240764101165373359261929887010327670950916081881450771290398623752980976522954695935906966834897749485971905721598242863351128003228108751647532494811716603368437182505571699465957316804776417109128526403292947673914236661534890241118693606764722671515711252005711832737390116007754980871396221408587195317093453451164157665197417877714572800478934670697760771359141225995601684801553840223519286957662997694845758904983721869796521143263906599528204955927145825149569445336302486662795341173385468277335627573921726803509060157868734839492102378771059819587358814531850388033190105289090606824837919406927762116066946435097778294319676142133674575564639502612470680628503175564827089464785365423938742841039639498955517261915080692538644896392765029209925488610956633839534096048833747705834674617417538373412266864099627128097124197741171594340779962163793367991183689099951386685370789344984650831594670102838178378570428155972309941068474581415265965135281248236435489832515680393913250054901912762638379994564014002414688288831512706389474741653482841527861920757999879201529265756990048960362160241287259415107353861915869210699747941391333805908796399835226909227234428780038353210110230113666790274073480162882467677516127401150313094879776715328944573542515314654447647399135585973073653583573106378139855021833933501856338553154293217173163682732795237457604496022854085982138887004832187147527002862623479063904386928688619082756737905801227100087141669467186346208039631894177761155464633152759346361231870030106817002753904043691250016970614947144147466525184173913623860661887632661704334032946392641942558209723274716928943138581290443724207797618291095704849176012134353798947188467332891284161484335589106814754791402253801156511475135111691142538003847133511738146368240172397611661282080965232382252399868533372010447492881997393699367723740995460963744918731449816966821498687736897616350665799582550242607318145728680310557461157712168314093153672428829720606975985197913083358180682399633161369189327602707284937262273694825561273883595244690676692283376747660201481382758969937103683994781801341068227743062292013205569735216199312741472160817952864914511448708284990869373878085136977816775608400833096263849196880112703355763761225251477083869603941786225455596890366782916452675246451943669770195659522057581113155411480123218048297832357702197838520221504739948285137309856232391381650574018105754366063057153011226182632325201456228450636945868639742449971889427845549667107424718926925694353424449365364387022679494399873682860384952817463447618663315598867610582428810236439867884422747370396862687274657892887124425553369884730525508862847933234949184332387137112747221823647712434946866794787853119977605201980455965790023912544145953124097289367269400109086250754216934901704970073112416349939847653483217510699095655656669954824307141326038275404304504757130898994083846778602644632705616736459480163243454735853607927671760039386847721562525874249657797824029541750797871810849345249437693671648746252378638078210538234764546936161409761798684107428144812389958229875071399253286034091321966866253819348391905379133452281)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [25151990491888110851714699422801408,412537369867630944446187895933322910433873514185861956538360382855331113278989,40242836246230291163457577316523535,43162166088271974506668072732368402,2874769910608125609150234039598758330965523,22123651522614437766670309037149204927152135701,2341268975356205878203608182898916767243801,17841979203952962171089765998240097505706286622,2700651024622568840187506703956555796487712,2700651024622568861949056900735418999676452,923179082040848667708503894229706420090056096976757762829675142697,184168653947468969907482902356989914389424039927339,3268310416200443119517873315373,121319355060043456867103957465123348651404796468785,329668746621658106478640128922217881141,26936109645076196025629157068283447,36997581385003233888797828038532669,30506011840787714267134194681093700,22123722304672342409354430502574941536594042437,30505982130226771093715440998555206,310731423766811961808789063,3288098111949878052395382513227,20608176126606247060095259744935501,20608176068576627000864955311595086,20608176126606247060095260282723919,168825992140099338964572189810940452432,168822178353788191757392843647003926097,20608176067368439159115060080811602,168822178997576250436449470955131248211,20608176126606247060095260282723924,904025729798185958063195223912990442339564100262501974,904025729798185958063195223920245325602982363512741463,168822178829169257281802673811880156761,110354703344505121833886135732894525798798104763994,20608176126606099576227859172466267,20608176126607575315749356815261276,20608176126606099576227859172466269,168822178997576250731579361735975509598,168822178997576253388018594741207211615,20608176126606099486142670068522592,168822178829178927655305885123625524833,168822178343872581299343827830370246242,168825992140099338816998237217774345827,168822178997576249255731729652649598564,168822178829158375473578510065982807653,168822178343874999741332910642953461350,168822178353779728981435571869367574119,20608176067367701181245925137555048,1383022527611693783589144779285969972239977,56249060128814157411831600179719363100333699531941514949434986,20608176126605804284194292234755691,168822178829178928835897505841037221484,168822178829158375473578485874579119725,168822178829178930164063079147588329071,168822178353778520055615952842146422386,168822178829178930164063079147588329075,904025729798185958063194807965137242451791734156566132,1383022527611693783589144779285969972534901,168822178829158375916372436424165858938,168822178829178928393211685665925537403,6866340340081591008015356972824160710291178674144904748669,1383022527611693841618912322399074852806270,168822178829212778758900767450355474047,1383022527611693805350990160007609935765122,26936109651122743585088175274860165,186104252075671479867153090905823682182,4991675297235325671585865571976,307095643360067401065307785,168822178829178928393229700064435019402,186104252313359591973633513748280123019,1383022527611693841618912466514262928662156,337644520323760029755662765191688756877,307100366303098983944167056,307102727774482833988263569,168822178829178930164207203133099384471,220665883797433188340466011341791075996,168822178829215196610521982310196321957,5068930765724895526974916828529872650256398669799410438205287824629416,618765962612902286007680276920150469853448986032752711519586524842,30505942508891959097928450569903787,289791906470754029510015992413751484078,2482868981214209553226515908744719272124079,980516218044207988565208047281,329669314529129430709013854405904572082,168830211346811929573527469523460071091,2177975978505551085985093275964985951395508,20609037850156662087422207643229877,307102136325647616044310198,2765983910492469977372519177191936145366711,265862475855098635551324653110103121592,168825992140099338964572189804229566141,307103908510236331661467326,307100366302907668382490303,307099775862982121600982721,3723874771756197669667310640835,8478221253775324537201126154075732227026791072278063091597910717739794238067006286778565298069188,1069691426925276478632840240838,2177975977126149143183106119928233918471879,1481077686832242582297137764856648096292552,180795615781165130086607510028566929097,265866208472098048201201292958958624458,265866208135380777286110816674767183563,760324676095552307933843865378310737504762158498553548,180795615781165133038158619416132886222,180795615781165130086607554010105552591,180795615781165130528878979239771381457,265866208145285504607391823870806204114,265866208145285501951060677256630771411,265866208145285504607427861463918190292,180795615781165125806224226411555856085,180795615781165130528878979240308383446,1481077684479304769848595464308952161066711,2177975977126485881012253902192330083409624,180795615781165130381305026650094968537,17841979213260235449396274570698554733327032026,2177975979803763948694274758441337442803419,2177975976558271400560494183321110229556956,265866208313645347293872394642911665885,12132988410529731234207171807485343683348045534,3723869935315049426203943149279,4575717769086439512511479324384,2177975977045296821475761522243345920302817,3486156429862948599618776080098,180795615781165130528878963847145594596,30505982130226771309888219890622181,99393441059059558270625152654517589495311090589415,13756440312278683612924949500141469481392127378320999849704,1484751216707697327818607686333125665321964584412126953,99393441059059558270625151448100707227490019450602,99393441059059558270625151445591769880681915883243,140904982957844818854110675392664805100,11329464629925234794331211850185091446995001072,200237143678932442234154967372143422803200905780977,4460688102808745235149595802857950492928089843,760341120219373518709685990846736519116872301961748212,1053711263092479914635691972862037320771171864291679990,707647312779105883296710793986709977737452306056037327841736007418,658252848312149463256795434272008807544915342704485530182644932347,1463489344625859698052611036138544431565215602175910301092381867507500218994430405630003240159055247412751446803585422627896068638848464074153728,307100366086899813547777793,168831509936067657213160416713872711426,154207973622649109478481197839203606275,546330414350060317990332125799216692402529003939438540164006256390,921533980223490310388024151605154321805061816319459314676545363720,2177975977126178853743753803146270494695178,1921986594145951935965295767297415696195343,3288119874385482509203531800336,4991683760158766779976407326481,70912369782674520672795664063962204208562488434167249878753046,1682412520169760777466297363884065855479577,168822178442911411219633093709824007963,318465352615289719601841574524179653301371328051321335528491700889001916899101,904025729798185958064087709414703654667419201123426078,310731423911032703000911647,26936278010966315509361283783237408,11182284821114529262358108370695701348401233537849581117218,2765985240126113954361425273305159337647907,1383067729396464334012088727696439292862244,8478221253777267287619126325316037802571322040543173894505086314786974552357847821919234912526119,310731423766882330552966952,2700649695394573077028165942005003567243049,8631775235681387348429593539800213840495254940630431833898,2177975977045296821475761612308741397946156,20771703161649568810587267012697902,20771703161649864030567636884463407,20771703161649864030550040403451696,146161583097677734037574588371904719749265895202610,20609394425247961351347231468232502,170161792617151963268146231800584150839,168832158973174973033452199710103117624,170161792617151962825190186850931646265,170161792300233266368111272671420817210,22123722309989984866267089527962498391608926011,1383022527611693805352466043648694775160636,186104252313359596696378314380592455485,186104251986525289781196382973313916734,2700649695394573056479378992011259390992197,40242766921588976751982916153122632,329669314608361218967845431165408780105,2700651025271695108202441393321888502423371,28558900523671823842946676698160972,11329720546191831429177296387384487438121705295,4536115777825301100790985236304,168822341306391234731265132677156347731,28558900489820572638087370983251797,168822178829197066265543118548449271643,307095052920141854283800417,319035328145097603719424473507422936930,2177975977126178853743163345087556204535652,6228813244119153518723571763990166960690552828405149966181,12162644961837242837086494082941278142577815179257053618024,2177975978505689735269788818837317981052777,168832158973174973033398127923245817706,1595444614258393909826642828961561275319319438706188139,4475538754757428636041913808066766589757007864848728377255014913122157,30505982130226771129706851936804718,20608176079459025755046030674501487,168830211544929491345733783996891799408,168825992159932977289641647120147554161,307103317926195596804104050,307103318178397175936851827,168822178829197067003466933501337804660,20608176126610970003109259564556149,20608176126610970003109259027685238,307100366303112178083700599,307100366302975838641856376,307099774854175805069991801,337644682632591943587376195696091602810,4714342874379803979978128138107,20609315139055679273643163684577148,20608195960244572075518173006798717,307104203189646202951802750,307104203622125908134862719,20608176107266976171547088184942464,20608176126610969877001872391544705,337644520274276282092053875058699804546,20608195960244572039478378723549059,20608176147164036831886691772702596,168822341306391234731139031891885170565,168822178997567789726689678217716965254,353595255054926325077339456348680691591,3424326295380596937327513257248379833487334138752401434871105872338824,2983764625484199120498679054606510600363913,356918325044291887705864444377319972746,351601413061152224214249216136198594443,348942957069582392468441602015637905292,354259869052722055960056830256759283597,343626045086442728976826373774516526990,346284501078012560722633987895077216143,1383022527611693795679583603090576538345360,170161792300235683924368378778368221073,6228813206115516428318190507457458707338423374938097655698,760307502113160066226074689418498050457677654216777619,13143442065967976020236445921466012287449149139066489806740,2765985240126242719469357084355943376756629,1053712000310917601258002351844624578029231796629282710,307104202613185450648379287,22123733202348796325751747114245890527374876568,20608176079459025628921049973268377,22658951087114342696417313383865929538234883994,168832158656251441906094482933015256987,168822178829197067003466924690212298652,20608176126610969985094860518203293,307104203621991767179370398,2896652329410025795392390758504330125451167,168822341306391234731265126079012577184,20608195960244571913355597045571489,417983469384161331827163818248659769125278959766118134286848728995,22123722304672342409354430502917219509543116708,168822178442924711617564414644201725861,2075224030846532284502930436072485063124215406804108184473410434396376793457205158,20608176118145094614493343409151911,1383022527611693795680616584721106865790888,20608176151999740110312221243645865,6866340347755634449676504123043015135574876682074515054506,99393441059059558270387459705822531031196823756715,168822178442925920395665954895064506284,2700649696043699287013628272200008152391597,22123722304672342647048589747919457661190938542,307104203477876579103514543,319035328303557555082564034023439343536,107871944737768456139605228221025066377728120091678588568444849,92810974297361477849917432359441111885541865004978,168822178442925920395665954897480654771,168822341306391234731265126083308036020,3424120581194976037614532145949152673512829436724986987338045182812085,310731422901973498258268086,20608829785553541690190824626724791,337644682632554458769553936689547059128,41982057440110735013143753216148737013233222206979852658843994514274950709621300616028252892598677917586473416450012688261049,2765985240126113960406054371378305211178938,760307501042462914639459527770323053570053829772287931,20609156686355804385855452085624764,20608176152003281885174369182326717,20608176118145094740609528554332094,278652765851048009010009255104319790124779232482009463226500096361989608153023,11329720547526008808286568939819482787814318016,447628265661634998535138691523271717266703780029957196423369072577,3774810522093561772947655460266048951690113875225681881899110236266434,417983469899142690917182318765521688584947288761849536179060449219,168822178829215201333483015106034147268,2902096847279968426412012474067656141545413,92815345907744629510405950851358845418462343241670,107068475715638961001768912960405853060786906830977845694668743,20608176152003281885211757947166664,92810974183005333942904753695566376666061112188873,168822178829212783481825767051128741835,13069882280005967231226294106265034761946449658709952012236,168822178829195857339759532716293627853,168822178997567789726815772409139830734,168822178829207946155125728250884792271,168822341306391234731247133676910583760,253323245952945832698175731067048595594157022633790660824527704050053284995025,2896652339551280122075861096601759134064594,168822178829193439488084274660925251539,20608176126612298258763356098011092,28050395789628903723804940300043905764024136375175848612507921353814417365,1383022527611862194212028526121580369846230,168822178442928338985319062287992528855,51024525230059290063770277055304643623489486947939633202307032,168831509817235082633918801613632708569,92810974182997358250381769100331853483700975149018,319035328145090348983644942440251400155,2613537408164580147338714363652703422128092,13069882297179592789748806809093413358381344824910690754525,168822341306362220511522323987220570078,1382991290510552544545243182284752110559199,22123722304670314089144142156515145892776779744,13535760970107591398607031988624113805542737071809115856865,3298179350409077466809254387682,92810974406265794755038829036970330490625853595619,13069882280005967231226294106304695992638838489734988275684,13069882280006725543675330079251754853684008036558853742565,24442999794684810675177137920034370285268246502,96623378595599631876955210676384084783382627897823305381978090,20608879303152013457997061953953771,1559526750019393198509641865484482850999885518608637932,22123722309989984796941238254587635778406850542,22123733202348796256434358764834591245690478575,168822178829158375916372436419602456560,329669314529127008577261581697711349745,1383022527611693784798070598900599146913778,1529960702877365596240735352364027015700468,20608176126612298114639359044132854,168822178829207947778547299729746927607,20609394425247961189200049207189496,168822178829197066265579147345468301306,2482868979834837340331825481588136196055036,36665500714736486513458439752678450403711020434727853427651669206191153151]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 294139596357497767854403050112610691618776836111962561157633567369741343801899831663939242420484568170195516461581040703725925411039086388958366738118748833488744649305470828669042530407057155844112767548767924503055902897217529204509854383786733959476479151128336863563225520773604443693751196468090476540181962443307799643290606589137021564169069369984984260238422495177738976500069854388776798718499926446474594103867744636278071997227836480627505540110846875086302989727296045493171575654271799981745844509101849860433904142014943855492769156556366732137484754544478767325386481641036896513802852428226626342224315103234881276855224969840505114356792938665009019889058379126514270605241782334225508530341767716999318386525666467460850274620627441178114196294432617993444281207058372539927112268509672308838640793166304069876530073757690415122017592506269258791425985634518465742379362633877637459768340310604696623670337295531896993062706876134838580625464878471221924236592249427217641304528660025000691632285864113331499504361169904654575764630251026252283047239680451466001540503661050143600710633574085603938767042231658415123881911544439725218737520770131670194063771364325124424821313344397078180539974810191659885443643893113456121353490437680254346118777334247717163926869952944181356856528792162116714596187515942975224500291807670690392265307978082818206970051764667853526802668589999072804642070759113705095209251599383650190688801315769992128816820251020476797642482742436407538642414119843999611646396380188858571338966014822573304078127730823170462799234462350982027157535460952600854105149331381425664207206428597549230251927279753247817889624465742011839507553728138224080498286828849856220201274627740379814891318158845074560988416095951843933966714492641466078700637791326383743587459112735327209357636954776536501392230667047700085243921812176396300930162627649628782119703120329144894929695444661384675783016962292005411277256590025368959501589188736418426853547007821694279025390538010755150164027996334324598320057125678119267889732974297232320455928231712620764883989139351463932485036922881149404436749975557457515478635746439687733414426305201242005005935636210382833722820235688905522730038686377484194326914709402316014906961814354908433115125383707687456932988003608102973582059157653818955920710961479814501103538945896037528871350460035664954338819182500642143068333036694392535720760191978397314599031249895876615068064442623698349334725430496547277454349259393215937497965493170833266194690703057544591631551289060060131220442610197602454336588123317960716953711569287251237602198007018946669404348660442680600336100332350762593959003675037962133598941116433718001285420795364479023094735102090453065881085707337991085871226435885932321664594022436574164690665979172281011183973936355070933293338540467666272422430631942325195037774021777311839603676984296203049274186579409454730336495814993898222799308688806484362289736022400644894116258172368334260796152205977868045630768521572599476620286565335191724912369650150490779721276692591372351957765698239043778300915227340158825307609713697646771054549167265716144428068491928476463820094038868354754924213367669932394661942654106468035537641424215736719412629784040175748044409917741577719080807493964086115762661736468707455196681787976296943127524633345477848121024004412825942024279403769973286286871114993918427378131750146249458311921810355613722536101291114866688811667663348252737748299392837032367861809098586906330267436508099473513487297136957030203705783112281657582183426115891134718397138277000139723095537851559953877180298278976086336264955482348618592089719817158563479006710572454484175551577681512773671386326291839619785292732344422668572979744546095677715171913932097028465369518473137138307234760451452429761862793237905450691964484148096938152168361405914616119307270282264664459439611858365958848587561100867106626265198417162121972263455966215680169025156506679514306266810033602977896276366747659534513031496647521392561530625238470114361765310941354834737232490821750095154323002603802293630196759699780166661946926449360740475519221950938224121251990242365184635607157073864674250139619864566488655311442746017113709841096071888901775861242458890773405071456199129097269679989404793203804415019395275363688309027066783186520762287244490484533563429579586110857630551127475204819550268408006014157215121613322661689921318672586343541710624527537696222634807989414557488602749339440)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [417983469850057935182691926622460972989450019379888495639469858817,20609394405905148075365978385358850,92815390247849644976762353718356542985523043770372,11330003710976084910948662339261036257350557705,200732819238884918937041060379882659850,1383022527611862202673033379778500631994380,5796806539405669990201558994440616487319058512647167339732876921151506,2613538739745424577961747723998562636144659,110354703344505121833886088583311677182776329904150,191471522854907591063373395578378024188335582453783,20608988302330026630411814737289241,168828832142977017508632364917365153818,20608988302327370299265200561856539,20608988302330026666449407849275420,168825992318389304531473313592840036381,20608354416567091306466213428994078,20608354416571813961219042181521439,168822178591464214605334802639930794016,168823639380576855989172765896904810529,20608354416571371689749830440067106,20608988302327813021100954394009635,20609315114873620439880902889709604,11419364587442217206105100276417783672640905254,20608988302327813021100954393813031,168828832479714846656414629013530091560,20608354416571666387266451968106538,11329720558159832536891081115285694593410834477,168831509757782528677270878020889485358,168828264265234394896695757793676238896,20609156662172713110982586842751025,1383022529072245211741067164635024094699570,11329720558159832774582823393461890886606528563,11329720558159832774582820884524544078502961204,51025383667046394807761249068605551820996451053584843201323061,1382991287021581874521524824874190039687222,51026070266955068987073867672379911399624577623473592547418167,20608354416574323240859218006024248,1383045128463657861191380121408300921954361,168828751290655310164034680029366984762,1383045793158508087451970493742538407583803,20608354416571371689793811978690620,20608354416571813961203649018732605,168830211544919819495788401669398077502,168828751290655310164124745424844628032,168828832172687578156315582953941377089,168830211683569104191331274001427734594,168828832172687577565857524239651217475,229799003175722169552807838132234338981854355814274171311475067448206851317834,139265927411262547333378944202993500852381338031407743645014655113568783259452663050379345,12873722867948759015879602922486427826207916425012324704340,1383066398789046788376956839820155161157717,273225011587246313071213858931699771133220486535817921798604932993090217680988,760341482561184512426512629633255422780942858634502237,168831509450770976507632442739706568800,8141376650546379177017126190791409834591580829625416589411,20608176126610969949066064036110437,56449927384343608192917999914032398736242080855936834818121834,883686971291799192695646029586637911693633166180268042593209786476,11329720558159832536891078458648250420499292270,168823639380538165640452470120684855412,1383003253805685599427599785564155706351733,15745153741353426029747729712585247139928580216,170161792775608288296404662417627160701,3288119874385482498208415916160,20608661482532877578846217941033089,303084592433386069935096604523296596099,168831509421015682947571661931856044165,30506011845625926320829730280677510,11329720558159832774584029810344158707678224521,15745153735370926483165619799890099252045652108,168823639380556299527746704954421026959,12489800359626816159376453652197155524783120528,11419364609377967562455230534451053545910739092,3005542694289365975941809600739258006446229,3451291179967711032763108565130037559365531248488768670278986371473568,11329726021952888870247489269345047591824826531,11330134405994167371475478588906743922664317093,28558593474646200765710439046488230,5397725662351834653604645380264,1043088755103483468500437877823950727346448019424411077943553004159507971423622948679151263915,2075224030846532272982389322785384372212208635642244844709406597417688281489973426,1434212593266733816472164802399953412341076939930788098964468506831468907204853454262149161140,1393965406418228806918339477766406732685493,170161792775660278305384639370752434358,170161792775662696747319678987807498423,168831510064865411602769660455826235576,168831510064860567191492982087199629497,170161792775662687449025648777174065339,1393965406418228776690471620917807720833212,1287150349333966350923358705498887447890991694124327101,1383073047606749469278286647425976703131838,11419364609377643370758853189154214523864260799,11419364614695285817742603718825974729155190976,170161792775625211044269903610376495297,168832159131683288365928584448145105090,168832159131685707841007392982501433539,11330134405992138635297992015389345466542465220,1393965406418208999880219668917818047865029,1383073047606749506759709421962350764236998,170161792775662696747193578198241124551,170161792775655433894107961002125828296,168832159131640971239371076444197626057,1383067729964252950997976107766922661470410,5124464892984303537271277278963625311134043707034104120959951507520808972812195559736294302692336225280010822215658479819,170161792775651811249224234569007898828,92816104214737847633240239252991164074050075500749,11419364609377643360848079319953484549623029966,1383073047606749477742833456155006065975503,1383073047606462257515109551096767332098257,1383067727935932740709630047971278844207314,1393965406418169348314587778715913442304211,168832159131640968287387621495626277076,1383067729964252950997976450044895610544341,168831510005430982825057426491041128662,1383067729964490645157221452283047258366167,760349525548857154652075476424461379501505607986749656,168831510005410434038107432746864877785,1383073047606709863657001495323777676353754,1393965407067295621169358375761982210449627,168832159131682076930883394836155080924,11419364614695285748426424295234290076645499101,1393965406418100030926238367416631757906142,1383073047606640537805728120461164474278111,1393965406418208970863343703110473349603552,1393965406418208969649695480922604859564257,7171763822041553235182321973582189459671158450528939898250317000876259,20608651522178586121360400470974693,11329720546196375164309580771376959729011269864,20608829785553541257845260398928118,6309029070233814146914589946707994590347842322958186904131302649897209,5486522385928107492499169877054231715665518842,168828751211424727879597649913987997950,273225011587168968129350077306279006835978956647116845789839345235016443601154,86379197741005638424691953787295377512464377645027517782302982,20608978397602704917059054470701320,206045106109574001941161993797450375435,168823639380555095324725947350716817680,11330003715628382896223674959343206644201300242,6228795286648624836900211459309915713614351155092134961428,3424120585413776923993557555441491206629315091556910490962104351301910,4991675296792387603650521899288,168822178997576257520125300448286777625,1393965406418209003504488424676847299076378,3723874771756197647669024039196,6277862084911917225432754810031110968809724349976494481700,11330134405993599285735957130122426039106183461,923179082457738341023506340853174617784341334479355645788915507497,168823639380556299970540613720418296108,168831347785746478041914672827089690925,11419364614695285817771622071071801498553196847,904025729798185958064087649963358623478800276597809458,11330047277755552312762297694973212341016469811,10789528959779435698740068642487749971309775834315948499252,168822178829158375916372436422018375989,1383022527611693784799251226558913965203766,20609037816302606725262097200193848,11329720553507697266520115930607478364233834810,168822178759844615819835263152668582204,307098003750571934491091262,28050395817606097421985975711794944673103767836592811541688110839001882943,168822178997576255159392484954413998400,1393965406418208999872545318938211407634753,1383067730289078552475905114271354229104964,1383073047606749476529185233967137575936325,28051919255364436726769603537131528149129791065929068021339282668551283015,307102727702416443855610184,6147414198649348688860100860697807816078299298189241771510674748776778,36541956938209240966414832804239251042351003574628,26936109645076196025618161952792933,92814542819531436361364187321754826025190007021938,168822341306391234731048953297972797819,6228439048539856234840736164900355426563493060235902427517,28052081011757850110586991162433862397115100236024552325348548554824491435,1364971656786358369491404813146155005265085494087655900,26936040320434881524086893888020976,7405778805544564516468771369430747673733362407517375996401,8478221264222026838672339134714641025588221576955857821057595368614538073300177558170657819304434,415251246918693908561385042598267489833929374328280543484822867787487409218041,1383067727448976644434349315269165016687099,760353179079839590730985147735482601306974061554770429,3394329331954633167961480234347080781578490008708022123784310967645573322023248383]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 9388642883363547159974790605629646950594564717927703140018470774533651324358331723112518855379747186053201364728317250339116808619944253255806814051377267382277207961015372265884128759240585654061749393267405372951698689277994800581893570019677785756146170739378984456438181539563806164712999161820206381000781772022154230095352760904506218627048774837371387235533731557127779575203333189136475871682011715915946020727480801865225559810762292773254622463947868120521436635683124298852460535398234202260948868621231304208770461250023435365901469137464340287770863480758300203847144783205180562130560655079973132777311707347498625903775803987038085049656421324037219627556251142609997616796927167164752173554349019015630571665889750065749029314203706168304762293057023978095257262357935058192496681950982975230984459922572465568808032505179252264301335076393201551152848188015706298295921987886280398481910741491422872865067293054759621960203942488311821221180123837211915985608224010790866294757388335799683922109295637973862808145710204643230203013254532073384724579103130222927106434002174014268487986483525626472987398032620145986312747097002800347919998982488954616258876933962468593036869858324163062635953462304551526350970299232873296476432370895140433425858304179130995373933612127781768100625486822432041828505057511357518943290639972062709388317260921689990873437089110574850431116647970795746791017690277983391483031264117120908638338039559551876651379685662080711955725227730873023883448310339523176706560502756703132418042524099308637139572257208772323957625150872848759781045711569790253514279917628566107574360562935634401033854020993735219712237768741321398541881058300999036659795022412475777872605456347810278482992923423824108969632731729400032621537254244308747576783299392202728485921024834688075016381551800827229384920376427604081057979307927192010611456884500489837802278772971956750223888990491038445294624253157349183638306569995976244498762708893209314197152860832408799213450713148029424876083727970936861271566737198118532499229927723587805509489151730749143621583641022541852922138125017397101987546932660420619310390001117226659744944367864662029531707490136087432847748330218365129361142488455717641807906587000455073627327766984842372219454381420539557244440187381623954978033569468456581797383452791475214959833807208171511718587473681624883549655310030105751246676106426598924498046013121842200154374650363316519001781541585135069443498867632693485341694780349591089793585104929856512265628771429603230421186058605749017424774419259703717702328712000701968608758714274838511977752330949449192349638640523647090395892409237012966514234433244582262157668428350128004290018881282238506185542753825340123544363405538907428177278621215496106796985349942069788950757734527948175331368935981573317234307195183529261130952445899258814942638353037602256800138874653100049400093321501111962842898446970267306370959316763826637708349400981912907829034745602559889661529580765154252354275287271064119752419022988975843988359765478639220996815275054669219182735199128520581088849044122056901528170121826533121262711297520593535380053005284039999391070840506956672860262669038724698815997968587016385660805974858729715490067308798318628187199039338633357221294747996576112948927336102078811955855826597228201054875066719199428245462297482909174963952004922912356235290280852690486229449531001787041919554462191874851823510580514278668937183253717375199433540420458612017162679946552025051976725695066947645789558768720449154845612216204290377256101808516095080520416212926662358599904141541256)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [28051946200501160979869947856785752619014604295564239493717897193992888982,229801543274525257806167784841048713027728283299244069468820620831645281690332,1383067727935932740709630390249251793281759,137757859044459551550145747193048061360192874455823,307102727702548385250943760,229801542816133755634582424700089279416283838294796803298022339138900874863472,168822178829207946155125728255180317569,8656295153737570329529639668898385261459653666663871652744,307099185603391875474269081,418006571644396556311654326669850113710515166363271263353844540331,168823639380576855398876926950896968658,8478221264222026838672340128808793980765883279839783731562538232247387375057440745848548196721627,8478221264222026838672340128808793980765883279839783731562538232247387375057440745848548196721628,165126735704545214383682645169391256151130133692061070316342016649824274504089168154567647,11329726021954511463008526814989551074107728864,11329840357495222192608854512126509568418391009,15421060871481805282479877808771193336844847421059589145757059328917198036570929734631,28051042953414493995803360451282760160830709798599146177310228179755049961,92813115571826766781455119013472142299147901707243,11329464650532001375740025422177131435030324204,22703541635300213360701582913317888925318816749,92815613549338165932276914228732748514691194495982,20608661482529335803984065707123695,51025775967935691970790682286608336044586203269627397429568499,340167312530445448284377540655611837689263557637102698617757645008826217374708,8478221260739913932636128981388914236794627803410067554041593216168478048657501062281392979813366,2045581258320766117578947345776390294919517526723434059410646302947772864399549438,65488953742607510803081855541704078866895121850846789364720639]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 591789083243481256755098522423839971497825470082352851706950713451637324203100440314542311210515414061312303283321920378709593452761056129689777620068217145147432117717165417168463407212723960318193618477222095116639152688548675072562780177202962424001076667070607988166793461262132128887360197315420385004947847915509685591056999425533667539146250861361577052813720570635007343008097857394339406955610803445733649426482925557913722314612442081651988605068805435832562668302895367066562762814168441105270106914285231567637902831299729457226459477391955242390792569126331136888608975124833988767534225669630721553830585019537965475954117595196065469873098881665598670537517329489257911239305196556854381609124247330958296940066582550404087471091935026709140650398575062103738765647862436497051143143319771499365952279870979017747618181247198375250802482780653575284595014003696969809221768850528413676742006475626079330837356799302363372443460921270279151664590109403182152015440801356925329632652284114650281218009496954581724509316617177057531819098605387994691647472140412975846615368172201612150303775073758808099123411293638291270102473937984624040244020668364988735781227865988398064157650113165877042268426764196998637029051583106606709532302821535060712597418038311903776869988719154333932567963684057856674521844102203951608999434723005886400093997554259450254822737672051528909442842315515460120768600485888741578828375117198886018466306469090861819390601216583288685395214711856285379129906577942625099023469236857321635116175079048073489010916949353125541124682628306005354518529708579026318407529457986228651952484824084159360956698038700140269583495861562422827452087014869592481097114824528749633324042131721431948100761547309088228804450521568034635739542772958457062117693967640887915802924846118372996021517114523314000383570633145843663737832668315915015120000928544631425384719314908961190279686207634566330911519923629109215392270353749612088622531768454482328195139499607372914306984303442676523893320981362120226422706219757134764208295984537142328905774104568840050781210523720745940609796225351326494619381660186421766048949082344841976712956583370750705823691690204686702800548402825891955941455144408140357086545875511740847863139753177419103339776008213499925458755497113372730524508171789823035291929295372375741587519575318555863582139140206624312414518415414706463458577819581985294419605944388805142280183286160454403541282029521570329248152893146572920203665232215350109737697529763529797154779595131534361763928427617337562615088236771512335700870725273063630728601814527183881596844575258002417961790880191453599195279808665427641892498185668407741712621542603886903348382249153836694194455474660794770297310993727575613061542542358421309163240943356702329384280644720725181433841563981611001057603915898003672989761809857579802396545884066789130615390679365916)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [229802426886792078187206579219510117010560101388783211103322794000558735533145,37078760484187058052609312118744246,51026070278929518838568622659318386497773141843033869747889338,1882534243830288884609925550481151473997622860373934223995213565483068525526918343,1238648296012905937999852991148555588816924617571228211396909056993884283074643939362041429538871279264971,1034939118742665274979996213548451444921219210994719988826337876821616292507374122052308018615,28052080911361179393554086979628250694075695902365975227018266663714923969,766340586537006713878825682673140328099325370593453508,6277862084911917312545040741791357616761789425816244331974,126335341643389949163046582570604924094626423069852881201602765990150475574380470695208403,42293304870857291980855278336110185509227478476366058838307424654494411438960734587918172554047384849395160907301779716384222749613275369998391750839991580141659647]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 598431873065228605209392838568696317910453665413980767662098091897091978516470462552937224917002980544597288149976761533208248542496214874357715198964768829157857577537331664321790165746816886439672150083173554299244629501344143262132401307021518604286459690767594777826583223248600300070627773987731638706471990900763436709791644946064465505049438030503643270062330631158804376157151039143259644229775795969121549533411524101292845408954446638051412037334761952370700616475900906090643362415788960253159049879339354615179593371985846182767779603234699446680622684381728701005942236192304034342783225566373571196088041677037993878596336440047455956957028783736817523748535188352655553314431418209967104795917468273962324618304117332354494951293873836390590427808585447264906296418755824554798770695902664217277778213867831639551800089667024300907026139159635748508020879552389226966690203459495104928944989463661949803506383261735792180153437533323224934404775298441589538179923864500393740484548995778463825451071380280848394537652115133370879226402493930585803764187841202059770239694277420239062701152522733789917562374274875069555756487272211819603639893283092093033556201376182134101600253932794087581964196108116737030576148738405671228539832178754298446529236362424319313277089373786820628553092997426691032857426863944892440353380048767790923544351064910106337316230649637292882715372896836915704620046815902534624243296456029404251771621005358815381393852384213091524387456302564491479626244683870683909168187167936369372751070933773051527566761587084339329758582645600383458283098669105649500558768818533379319409989815968067954036027375046166456250293793440234257706320621640559079694182464015547258948203922599751692908585786499470355699707879385653628285413099175760313836231748516994087480942837788129442764417835521831445373344722393046838359983188755747343469382693674314989573410297793158920445568748442353201673723904197295450725057512622992534990670090268317271938223088703620395390183166563030304162274404714902349926771068746764929184874095554928676732529261143541911504630732283606308448082608074353742246999394261146186886418724147876398908933326761318431936199949694293340950128873607237631321867604082664183837423095799114631580059884505899357061309285957333659413206793074019017716497597554807115608130661476791153699226517300112524642463005244090747611824183289924839380145170989445777451291369208656619813180377200680127035504235768087128107657615264440537808759969314430218876444487005045041797227835307104653105138904606894581343682001847981946793657013463423867870001542623493258701050448102562790355086787211066841002280036267211217334576760027287832488033703573829427881935462544195541786310557489499803120418971381206369217960110569783700708128874314175066774381313414158438404088)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [418006572257466620445125487964156891641508738356163703610959996438,51026143868652514475680495151399350148205958543311241999394382,47487439157657456797123206459105932825951515466032402918755539924144301667,6228789297779755023058852822834950068174029106873940158069,1034939119167727885580230220866049816457946966329401243458160692021867849148772320686015030936,92815390247849644976762353718356542985527339296409,249905005610817709242132483662895359817,8478221264222026838634344855433681205564975963202229952706578817495237644905244573151351237879661,8478221264222026838634344855433681205564975963202229952706578817495237644905244573151351237879662,1034939118742665284931872976498710566682437916756896161549995955831071229494500375838180091882,307102727270018103070107627,51026437784498310580875173440894363427666029097673594941810676,11419364609378130148551863833111969821822986233,921533980346077981035793031647285646203027074262365188960636381179,69453588596506843862092553055712716459026351302925918155531853622435265726962094802253833236268558332,69453588567981374936155168615538160675703052931179211606699465091265986704423089156194679344976734207]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 835272932172763004765872413455440512658466192223850671651805326533799845241503324698077956808923333046802252088254248571525707201496638698818054488544805480897683887097949436905321097434374787787408609968674765606219409367832318342553477242050746229750349615644964439372813776139513066756676142269821432676513131154854913297596544609005122442599694177267172738642015943206179258989376156673017722649921315023883624284437730119723219794621322502082051327105894159171137959154055123850328600950922352175423296519022795400507437133828088540173949227175130345000569964630114374484061728759603577303334834671254343667051396376100149696512693063950921033832849018570517692317856955646073171800936596074235997742022568801908656874759190854464771768421653680110251298783626054056730305113664981464175327859074011103453346361192899721231504894679441405797671479622619250734566678943608013555109050796424353578975052666289590251624924180154776711915810570299869965240426525255918419565584496406968558998329427483142949631900018691233414443825616955074527003242914724101285964749808877573587964861702925639607852932223673985068528212240958168408987249065987726828152517531911800545690697282531749927931645688291636594991792523863099322786527853294733448178588705135114799149465355236946887807832777096238991729446881620900500401556092603148533245869942103355818683187924284151810628359677811249121599144949380923207105512258964467775856114803026970170835905383501743593359650699000745347344932562680063815565146051847328732452562479785359464722793818126511906150495093092071093109478506863679863145112163518679237011795308569226681330049360381039381035900845819683494225254848077853165082328550206252420547336824829471882102300344824158213972950902453918217912896402537576526467101305395413477353641677294828391127672804391247537967295001681445605390488793427017385085633635393363289892531958493209728051027720525554537018562685572748496006902417361345183846770133402126038037504718557411513343781942923779407206062562603972777275420710172992374554316280531399060982912671923797911082410584159699667001639914775786460469748498645620634687440694446128055668561315310539857761772295671618245357665900597496825480172223398028861411270054752135936051374715039663616595799253609321218191721599842268960566406024705579655754713756871650742813569094596955551927693205724700942215911794324286409356707472104930491116635019262966111653837702899077778963811244564166799085919318977553294216213688333601827056536400867534583288742270242931892945962503156914368406061408158418336317319452158654342172234098222003672692515390694772404927034280293882606020878666824524136195710764506356670272671534031309308177514964377932128429829970529019149983508070483425762266473210051210677055335787130742147224596752975379240966315435771525068793770481886090938122013756)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6277862084911158907537204690000683392406644527898257827908,51026389088892237553718094099251542257059588844135606214207591,750401104331372479100455740599687220724265048985561806316530739433,1034939118742665274979996213548451444921219210994719988813045596863767133778336051449504573865,1383073047606749437843263353948881165953450,1034939118742665274979996213548451444921219210994719988809722526874304844096076533798803712430,8478221264222026838634344855433681205564975969192560145555786180816162430677447747557985207036373,6228777328447256133439910656080751703678442857962234325466,8478213112596737429054631727947068541188230260820407359150034953178839473146246498355438131390967,70348685445104921338182501176365273761107937240248143540465374547482730965650159313502581417053440221385356225023]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 447091973070214288723432863044485624033241447566900735006886369290370815507645980407500393547436411560235823144919961800398152429203678291535795481797432701627227947184358996968059623348543344842064547221989582622387013645652252843034491288896846288747566169169239225302652593689536538844209952112409285932885471721944357034300881746748700332528976555773749193645236481629020558005882677803242704970135423786177019733621998867677564511062643176113552168656827713502663109509846586744141341215341023348273161587719416370515091305430419715020531633607567299008065790618877680661319953949527227007677894837006702801336265161282596316020900363080613096851180211159116779033260812521293516051640928813763360155434370004825329453725057629572620418752471278575291190649762622877891444922603411415853662531553757759583754712855498856445173003972350124288341742167197356012106435896209409185462116805475866019231722860245644858364478817809803490648728466517856924832259266010891460679784029669057870925236015916323628319531185820444825260374765029990815329714398442343828048561450277832047251649931297269613712206959529535100817563923047031088086426521027227278490303788660822186138843129973827854012155497379719701230473822329311988429353977591854330152937162826972660189904109688268335447333649449104563094619410282348905988098348217182981926415885967656699398344389506319388298533426205320229244615942392877910205042386618621063868477507632298526621099606340820347077231431895055766637997456219205112851087457902581067877378533389014131812565625870057337020209308502324420971128864140671381006441695223377603039525074162339525001826467303340551854849370656409839159797172866516100177018072414263374881112883526706363953848372408601268272668943227628938138791483719858543129121527600430109829804392102670570306607816170332353027043621687488697780872981692956200806226699660972898329417871583515865361279839532559698882472382567433689995178830226711945895261413314593917291081735403204937380748070097654414453332600098459030054594915552123025305279071912449600323042179389042437392716611107822725976139244367043697675562240278872427025785128150341165344782014938557135116333389191581465069681723364398556650333961347902895221003424152929769040231887404949050495345879358289024551885344843649696981025584106664329123061604309590582230662249225039943659635563313312067304713760582625827329376253982928519722007364761212602658253302912893574647392198128956793605643602042698099463975847951088127866292418851428451965049739876232803266401450414233071755075763468601252582705041796468252354623892798433898952844793394290164035519358867216466612710653663838773094723703461462767385841134673563438477587107526284636997940055812477303496093114823419048616666960209125171978294981671542388735218764190258042923875877138871049448726321516158960)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [126335341643391757199706569036676201772609766967128904882620098321763712815798089850923622,168822341306323534147406871908595018343,15421794621533366222241778022903497551663416336535976832326533567467361955753423383144,310731421695004396854717034,168831509936084580255975376109163784811,20609315139056564717358701743057516,168822178759844615819835260953108458095,1383057094192917834011678910033851467704944,204721720061820353606535675996443290226,168822179037143183881746559992517667444,92816104214737847633240239252843554092663380126325,93547434880005702377786338216935732903069507660408,467937006096295073540043585265932974884449609690373378249098538034489223757114833590734802771302996253554403824478841,166622516697553511900806251604017289822409763334778,112692759038189534632385729276087209483648392756703191183665787,1595444614258633489218098791864614787090063953909361277,34015230206426758912354645398476536875148572693278901893834514057159355006,552516585762063017159109250,1439800539547199471894698296217574672821794068941515396,1383048449667200116451419514073081434090118,4071369939852450982797352357681091524484345569552598055073333005888135,253323245952945834104295571629075240748559959691711055646310085930396221024904,3424311485839630092317119125029138989159401147523674922321691375774345,28051946220251434027228124855981607013078744505751080283001443857065323146,20157072229558741990195635396654206072770538013853782957186977924923738188892858329739,168832076863005829582693676738875402897,1383074367503717612973471047955221202905806,760349525236554165067627282878399664944486965796416272,312780482183611292366888736515082188322143916253080080459972935638195795977541768194968372553412811620930238158056292,11330134405993599285735956834127813325765389159,1034939117892414145271169436639439548261489345851520286143467007856541468566933550961759726524,2151285065788668902253125258727222697390485257859171341810465798336254402320943649823024851908,51023372778443128171843438885705441557344934311892044843428805,3773548325494663492370518092744,8478221264221176661619716207376876192181734260209990501238935220525633070045488645641753227013069,20991059121181031462365782289687427307894280611482548695038558815213814062450056074951569083382255852250848560744653884861439]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 38665733609100824122273611605710961946439623408426217322024871921870695716935875904555496226952334814538236938364997732090014384044857718346369718521785327796848940226382243598708318368599062910770135088112348229980299010828478245233922655166438868286173909695243096518094888385823087049525717269732821687489654328484991832593273257199126372835457953331644421803443968480486643783692878775858933061635137264331570306231633520489273663503116497747168361862361680749675515834196380335271688555069700154638706622408952022051341886230533558695029953801174368752018720961714012694810449908169483728025667808684543090853689155121292574268068020915571089896797307844495241125861388912642832787748702675739952223887804652060724731521971907099377160633494219903207312599463963949154442682079417267849170037981160310762172095033164741737789027114682585036409568369049291896611747144928328950140641143058459790648526139484358318367678413529795248962401232054242266709172739285231017310034451171832818146908618781150369951266338877012015771280673493749008945160403565729279123408253423776993750606455787533773202747970811117753166529244804650882641598667632239149025850857085446339405282059061097452342441916244230032067494554456768604620336067062535525175861564791382231857971355855704096304411448309725470350963590307421755411762554904652286801296005777352381422741546788262319128907116122270571506113058058386049761111734762683150487298348263467275021268667651523405908405412448549017748489948293301625815863091029294631297632419195703077771129480104699289660019974111475319110603710502469902273231604728803865182842657309361414756281656503176422953318521140257122738065131408574701054454973875616529449413450380085461982850048586030297350741728514062833663004319433300586274343990639877100694992592638450799965858608453227213338442713925022302513963604477749874667862551117886274568452830625811476419970224536913361056747116425922746611504942993477406156156939059344975110331645828593665525687060362994214683296512362605311514264463410684627776497968470767034560490782694929793990754717705434504838434195089226294649154977872456855739065837449225715891300942043972187418803748867924919166935672638290817223695120613530601516864012066889535582260359074343137652397766898382206088459064288279906936323332632805588709075158880650264347298472580484783372356109015167094614184426104115511571270930386244261189878444551978625769754289526399066178314415706894502658974086035972244050343457095377378973233180547663770748520015781721182127079284027242883840331135195398303029990586920283944273130617453121892177037047456846561938642072258582900597729907040528473658300148528297369803769885353945280523897496510414120640808409135188881785128267706785503730562561563372061628216211900717324126702390467267403182070470508314696101476070636037054086972362950216648086281851011395837496810901967348939495125908029052824124652817922066747234558002515483244286616265232650355082605)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [307103908438293086831127574,168830129751683872675860279554934320152,126335341539601336092604645563625451949217036821751935557294208802992339605726132932029576,307090920200847634854849674,307088558873510811219012747,307088558873506413172501644,307102432014022134613879952,92815791955315706616874436582108225527774368476307,1370957967805201417163056801065114061329167415106743444,168831509886574231943825544537742519445,307098594983131015152938134,168826235994547749209194130202132229271,307098003750571933954223256,16815589504900396403865275542078612630493310105,1921983935365441814893565672358310819507354,168832159131631296880488400091336682651,1383023860653188704165529812345554406780065,92814007574436047271925961177631165084231809674404,170161792775651807116649117114601581733,1383073047606749477738111053539981549579431,1383067726799939537114691758414479732649129,168832159131607114232025461394845740203,168831509936045894333753121665005857967,1393965406418208930963773600904348449582257,303084592433386069935042402984671849651,1383067726799939537117495699568878009396407,28051946200498750376581262550679729623553960921603574148614336917509778617,168831347785736806191627060908921334971,51025775887112823389700889779998397135214225245529453074623676,28051946220251433267029518468468949040609389375728033073403512594908064958,6228777328447256133439909844566467138893054864296153328831,1034939117892414145270617256480257770531280440756737860101199710547796160709518628637827509639,4660951429520616885868642422108119713402019509138513509070571682350188797755491723002680223335287780477611412,51023372706602282519915120865460547384478729409145493835066773,1034939117892414145270617256480257770531280440756737860113827376507752861502104795710490783127,168822179037181870983857869213364399515,69453588596499879211988715170831369789390835222940707629288210541114877095679376673807050836480732575,189001530099030629827222429945210484530286478089884817084938449293753687207262806037769648,69453588510921987506642096661186818295595034003711939961992807190024406659418852605080684680133586353,2562385144523625797578286382821332998759684705271524128371874990274896640568203483745370634900674867428802514966395596264,312791155337332025363961658406506623423123472549845179615861085620334691456536275515350973923578602946192385293528575]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 279408318468670497892448808762985680792215706596017042987837660516286290085226690737981069794506055219298291276502194317196277229380715317168413408151901152620404444861872025390499210293955984628692872227592432574328998690676735387328975342752892231262338634093618050422465212282587355692992552943163806788450937191938150644231370085735807670285193874584488335574199587336645543961253252088535284926276420644159127408530492602739316214899583582611083189916376962979783028981170976250206552634447627936226179913081623459919024714051425575117966565946507952899818525992972017516733747539844499940702326589846688806597657690597063103105933610477172677806769193387440158697418267166171756032696180625863518217313069078354840761102273100772430325910726016211200123049703889809996105441885645278465268644056283506612406541650845433423432279525795670726078991254459596798010286556123752551428162203949716310300169362354160876289467297239460472839122021178619158828402211199731675502901036447535785490770216484180905171946863828925707250790883509523292085412365273894179415931552306945698887912400834052659296267435920244074576006899276878622926204061391871667541405487828171156760807716739830504291354259765031438324843426969953350461513586880094041887425946888502631785756560544507702739817769249367764221840571912913879656881141706081973836889995623327312647754262325266699429101686248743559226240247721008908426361947850494932032918715572514076805576926690328775002353255212748155997694744340643646413695074291400960510890795430328326084424339567043406875109670913940936620237885979265455933909795127170355756365528075239507074118721284407450058955836925314721450096451243391744752135928149600203785531407237748048115166334680367243030109893362666060924424863803503789460498938585747667264025925188386250916078337956595827151310738737582908749164985982079763483110114029010466989551403763077869223426131325860194940928009093674407382789502680155028286615864454650553332171062987928679014317952659206374667496443480541701658864883438317539422215444935580088751833848233913415038116022247556826823663128713984542071342505650293615745666250420325415600313364113636275681218763117833960446664429161810023978069505381125414891412219045776832575658376203329839291423685920431343334407290069136089426358843853733577899640677411001063885881370946493578249439814744394981805858525973955558655541328713055769090826288701968074856372862100729958283754746812580061676284128952919146388955033097190404469430699371915746463124484823325931498312821715776935125971873540691329281581029880118995102263432225759218762568231924406641135337046595026925751672189658383304792136068858455189248863793502045611820654619567584877856872510369015897621540113173533078768425029398625550827664951785165825397060849226094706067351141860457495315143267300459335390531687422982122801721365991566317711732504909559860804977449119233476029113131033384409041901736647683460677934435682176059908584188596098031415202031666598103380480832864400296078399565265266045488040948262307697013251555067213)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [126335341539601336092604645566437716129306694428312727062728913727470798559752199904276196,126335341539601336092604645566437716129306694428312727063134561919543831968231144929996692,1034939118742665284027247279332177790279083564403864142116490808410374421775220379820643954591,38182514110632893562410716158963168205493319916283075382976426439219329810944161701455289755597319054350757244890,38182514110632893562410716158963168205493319916283075784759977361274607139902151891614750280023867151958841339888,774433390889115951027731449115662281149149603187685072717850509075330691556463884623946964635993258346593312594917456654700644605826686511067135]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 43137642765874877309262276380071674812884725495740125932076355055598499206070825112470592450303175135001863342377545603912936886995506930561423642806142203180481179391704849751572134341788594967875477351921370645226225917341111393864079544578612815282487115859557002221952618257134036658882140377743532841455480073388139677275005821429122349089498789504451026306355241637867241930842130885159926891964057828410151455712659123419675410346847165606452917960856588644819747581153933071448654460314275517165632280857642777439184758999892354723096159279443027540442486702735900820914242376481659241395688373283466102410877644090684093630869371720849184500189436607381312139657514614005084343884536715118426988161874091325956612792117468907167714836893202838333771540881161566303136060102725301398259310648607086101638993969516220499685727489369214102184485840981315401386563277043365178376030490251721465903164140375574828682354731718401002882038187327271121724837924785097748396370498285802835653856981956744351216114377900763330339935433379707210472853891584824421300269292803047712388226852913506231330127341598278144476996931556486484701725856791549169349377005280705816440585291739358094054108304571352654116960878118824807326323330394159002386870530796102357687493135028266622328789871807526105293905737436186381882655006091837602699856616558730757313153426479129188050585414464334820873347142368130814738988915741238360125900681831360996659231476998253288091657604186429882042687886948566068863800761089418857201417625941090511002747561788504070494354210938084661251892094762992319054149519009294517354282198550173735251514432303272960483748168529166826918407838715638852580237680593455959146864629539449105551665809751316588890202085676880827492980206600219584137410233556339509603265738946455627807607068280086834482359285297150250593597648695501882168687686001015472602534692413933789725344513983063939247150094644721058879482093022661210034765478256113278385171070948961795981282569760137931784087482735853770475017468473725692247421481682337278547252955164279778562559416895406101419204384422753094556149289254023334834476610843700124780149146311134203616674050894416415759230837058771101140687515555626072428166677454543405215009021017590826395470773920966534197534818425080945367041587004307918474628891945580403735532448724519162949723724453570189521602747899094727868284485142969603553930992261383952850046778562803356107514361396583076396771312249585133802012676418935687333604452466208311059267561726135155677956182181309825249607374675229916755232331193063804584805128308855438083764454834855127254260489650314020729142959046743457187569938379083550373176099883258623803870544707170336339210889430054121554971982939570381804966187390565327515818760209537786047073419824760612560060589195460220533184986344628257040974242994537700037035732825815849854894834725909580926)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1882543288761397243925998293811462103474538127018551859406396983337161965502050538]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 235 s16 12288 (Replay.Compact.unpack 235 12288 1463923276557351504115814821651958918179678545737448906954966814112471846859932019607444592775910170785948560338693820494410814878086046432880954486043485769297896470510121117596831386979608582917688684554638248679218748402714376957556627659509885795025463396426054785576551964423174355785742056039712931095470288589865676293446184498000778217115846545233961706144138119953943317153570185481117282580133097333262475601727176084914429952796592590018055806271033919170968168225400516672395079348130659379424174082738947113008991921868368874089643920911438730601026437461752088665979085139510000628260329044903901447032919791193187132075987686382633861799073658066125158425066251839825554851668371699509850856417701881008910708221124906068944777863975200136442128587537297943604632218298692855242845558272096011107098534374106703107741309218873565083318862260974438084846820683112968736249301986676946155650911155143212623871097817008526088040790748774363101623991348803294810319247813630915495485186720163706398528713829117066937070730615684359279700031978780008706474114550036776410796714399125937480300382468493007516726905098988363308755932926169659499488692314636815260571844899215069923051906447423719639291588837792902447667691534932730959012488363852306171139962271596313004)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300090599845865852269834751008998528248996699843019200004104 := by
  have h := step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c))))))))))))))))) 12522
  rw [show get s17 12522 = 32566525313674753300090599845865852269834751008998528248996699843019200004104 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300090599845865852269834751008998528248996699843019200004104)
    (b1 : f 1 = true)
    (b9 : f 9 = false)
    (b12 : f 12 = true)
    (b13 : f 13 = true)
    (b20 : f 20 = true)
    (b22 : f 22 = true)
    (b27 : f 27 = true)
    (b49 : f 49 = true)
    (b52 : f 52 = false)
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
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300090599845865852269834751008998528248996699843019200004104 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300090599845865852269834751008998528248996699843019200004104 : Nat).testBit z.val → z.val=3 ∨ z.val=18 ∨ z.val=25 ∨ z.val=27 ∨ z.val=41 ∨ z.val=45 ∨ z.val=55 ∨ z.val=99 ∨ z.val=104 ∨ z.val=112 ∨ z.val=123 ∨ z.val=126 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=173 ∨ z.val=182 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b12,b13,b20,b22,b27,b49,b52,b56,b61,b63,b65,b76,b77,b86,b91,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have b12 : total t p u 12 = true := by
    have eq : total t p u 12 = true ↔ (∃ i, q i = (fun h : Fin 6 => (11 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 11 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 11 (by decide)]
    exact eq.mpr (j9.mpr trivial)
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
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b52 : total t p u 52 = false := by
    have eq : total t p u 52 = true ↔ (∃ i, q i = (fun h : Fin 6 => (51 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 51 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 51 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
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
  exact block27 (total t p u) result b1 b9 b12 b13 b20 b22 b27 b49 b52 b56 b61 b63 b65 b76 b77 b86 b91 b113 b125 b127
