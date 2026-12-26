import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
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

theorem bLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 72019286728707) (leaf 72019286745091)) (.fork (leaf 4268551) (leaf 37933755179011))) (.fork (.fork (leaf 13745036271623) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 18143619719177) (leaf 48933166587913))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 42334217707533) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)))) (.fork (.fork (leaf 4210959) (leaf 79715733987337)) (.fork (leaf 79720028971017) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [3, 8, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 36, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 48933971894293)) (.fork (leaf 47832447000599) (.fork (leaf 31339772583959) (leaf 48934106112023)))) (.fork (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 42, 44] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 27, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 43, 44] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (leaf 53332286906393))) (.fork (.fork (leaf 66526426636313) (leaf 4260121)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 85214097530899))))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 51129237069845)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 29140078370853)) (.fork (leaf 55528894341157) (.fork (leaf 727958917284660587363893002246) (leaf 31339772715047)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 28, 44, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [9, 45, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [22, 26, 50] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4374823) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 63225610018867) (leaf 31339772813363)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625468075538427215415115796)) (.fork (leaf 66528305684533) (leaf 4243765))) (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 65424633258007) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 66528439902263)))) (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 35737953558553)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 69823350956087) (leaf 70927023349823)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849))))) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430859288579) (.fork (leaf 46734412161093) (leaf 802244386511778662864833232900)))) (.fork (.fork (leaf 44535388905541) (leaf 4276549)) (.fork (leaf 4342085) (.fork (leaf 47834058006599) (leaf 44535523123271)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 50, 2, 98] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 38, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 44535120453641) (leaf 57729259986953)) (.fork (leaf 57729259970569) (.fork (leaf 48933703852041) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 66527500640329) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 4211019)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (leaf 827006209390692394298373619726)) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 69826438225999)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 4] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 52, 4] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 52, 4] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [40, 44, 4] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 7, 103] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 55, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [39, 47, 55, 63] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 53331750412361) (leaf 62127843434569))) (.fork (.fork (leaf 44535523123217) (leaf 53331750412305)) (.fork (leaf 53331750395977) (.fork (leaf 62127843418185) (leaf 44535388905489))))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 53331750363153)))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 831958574084535202057401466896) (.fork (leaf 831958574674898568059919368264) (leaf 4309329)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4342097) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (leaf 53332555800661))) (.fork (.fork (leaf 66528305946709) (leaf 4342101)) (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 53332287348821)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 53332287332425)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 0 4 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 52233044189211) (leaf 67626072629275)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741)))) (.fork (.fork (leaf 68725718556749) (leaf 861672762837914890463374573596)) (.fork (leaf 861672762837928402911926779932) (.fork (leaf 4227421) (leaf 4292957)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [42, 38, 62] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38, 62, 14, 110] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 69825498701855) (.fork (leaf 69825364418639) (leaf 70927023611999)))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4342113)))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801482793059) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩,⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4391267) (leaf 57731139264581))) (.fork (.fork (leaf 57731139264549) (leaf 65428391780451)) (.fork (leaf 66528037642343) (.fork (leaf 66527500754985) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 891386950410734484999132217384)))) (.fork (.fork (leaf 891386950410734484999266435112) (leaf 891386950115555052973120356392)) (.fork (leaf 70926621089897) (.fork (leaf 4276585) (leaf 4391273)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 18] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 59] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [50, 56, 60, 36, 20, 116] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 56, 60, 36, 20, 116] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 68726792233005)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929871) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 70927023743087)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 65428794531939) (.fork (leaf 68727597867123) (leaf 66528306159701)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 59, 49] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440148023) (leaf 69826975031351)))) (.fork (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 50] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 50, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 137997233135739))))) (.fork (.fork (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4391293)))) (.fork (.fork (leaf 70927023825015) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 69826975227999) (leaf 69826975227967)) (.fork (leaf 69826438225983) (leaf 4235779))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808625) (leaf 70927023808609))))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926621089889)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 31] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [55, 47, 31] (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4571523) (leaf 77524764762243)))) (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (.fork (leaf 78624276406403) (leaf 91818415939715)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 70] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 66 [65, 68, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 83] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 109412615250051))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)))) (.fork (.fork (leaf 128106594902153) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 84] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 84, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 84, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 84, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 76, 100, 4] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [68, 84, 100, 116] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 85] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 114912857825423)) (.fork (leaf 131405532487823) (.fork (leaf 79724190703633) (leaf 88520417992721)))) (.fork (.fork (leaf 88520417976457) (leaf 88520417943569)) (.fork (leaf 97317584773137) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [71, 72, 103, 104] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 80, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [80, 88, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 117110136283269) (leaf 1000319631452557349114944307220)))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4440469)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [66, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 90, 106, 10] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 106, 10] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 1005271996146404661023355322390) (leaf 4407703))) (.fork (.fork (leaf 87421711769627) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 103914654638235)))) (.fork (.fork (leaf 121506840682651) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 122606352326811) (leaf 122606218076303)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [76, 73, 79, 91, 107, 11] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 0 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 109, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 74] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 94] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 106113677910161)) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 1030033819615609697566438064160))))) (.fork (.fork (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480)) (.fork (leaf 1030024147065341137164166103072) (.fork (leaf 141302345244833) (leaf 4424097)))) (.fork (.fork (leaf 4456865) (leaf 4489633)) (.fork (leaf 4522401) (.fork (leaf 4571553) (leaf 124805644050563)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 95, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 96, 112] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72, 96, 112, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72, 96, 112, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 76, 72, 96, 16] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [80, 96, 112, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 101717107876007)))) (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 128105521160357) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [83, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [84, 86, 114] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 87, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 67] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 91, 115] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [84, 67, 115] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 84, 91, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 92, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 84 [83, 68, 116] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 84 [82, 92, 116] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [82, 88, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 88, 92, 68, 116, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 97318390292525)))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 92, 68, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 116, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 84 [83, 82, 88, 92, 68, 20] (by decide))⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [84, 92, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 82, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 94, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 82, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4571565)))) (.fork (.fork (leaf 96218744414351) (leaf 105015105904783)) (.fork (leaf 131403384971407) (.fork (leaf 131404458746023) (leaf 131403384938639)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 2 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 21 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 95, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [85, 71, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 95, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 4489647))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [85, 83, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 119] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 84, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4522421)) (.fork (leaf 105015777091735) (.fork (leaf 135802505322663) (leaf 105015642742839))))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 106115691389111)) (.fork (leaf 4522423) (.fork (leaf 106115288719541) (leaf 101717107974313)))) (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 136901614297257) (.fork (leaf 106115288703145) (leaf 136902151184565)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 123] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 84, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136901614280873) (leaf 136902151184553)) (.fork (leaf 1089462195056333739223231430712) (leaf 4473273))) (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 106115557187757) (.fork (leaf 139100906021037) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405495)))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 105015911309487)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 84, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 84, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96, 76, 124, 28] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 27 1 2 (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 89, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105015642808479) (leaf 106115691389089)) (.fork (leaf 141300197744801) (leaf 106115557171361))) (.fork (.fork (leaf 141300197728417) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 80] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 96 [94, 80, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [92, 80, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 114912724066501) (leaf 119311307448517))))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4538821) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 66] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 106, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 102, 106, 110] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4587975)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 128107668906181)))) (.fork (.fork (leaf 119310502109321) (leaf 128106595131529)) (.fork (leaf 128107668906121) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)))) (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))))) :=
  ⟨⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 116] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 108, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [98, 116, 68] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [108, 116, 68] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 108, 116, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4506061) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 122609439662223) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)))) (.fork (.fork (leaf 4407759) (leaf 4587983)) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 132505178595533)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 111, 71] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 120410953392339) (leaf 133605092925651)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4522451)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 136905641107669) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4522453) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 1163737994057491022557568221270)) (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [106, 108, 122, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136904298930377) (leaf 122610379350171))) (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 120410684874907) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103053717709) (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 102, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 126, 78, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 123710025195735) (leaf 123710025195727)) (.fork (leaf 123710025162959) (leaf 123710025097375))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 141302345490649) (leaf 123710025179297))))) (.fork (.fork (.fork (leaf 141302345490593) (leaf 123709890961569)) (.fork (leaf 123709890896033) (.fork (leaf 141302345474209) (leaf 141302345441441)))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 104, 80] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [110, 128, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008828317795))))) (.fork (.fork (.fork (leaf 127008828055651) (leaf 129207851311203)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 97, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 81, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 113 [117, 81, 49] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4588005) (leaf 135805190037703)) (.fork (leaf 127008828350631) (.fork (leaf 132506789404841) (leaf 128108608430249)))) (.fork (.fork (leaf 132506789388457) (leaf 128108474212521)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520)) (.fork (leaf 4588009) (.fork (leaf 138004750229731) (leaf 131407411962059)))) (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 123, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 99, 83] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 100, 84] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 100, 84] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 84] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [124, 100, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 100, 52] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 101, 85] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 4424177)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [117, 103, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [115, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 134706483716275) (leaf 138005018599635))) (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320661) (.fork (leaf 139104664576213) (leaf 139104664576181))))) (.fork (.fork (.fork (leaf 134706483601589) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 1238016210652010589123188785268)))))) :=
  ⟨⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 123, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 114, 106, 90, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983604852)) (.fork (leaf 4424181) (leaf 4473333))) (.fork (.fork (leaf 4522485) (leaf 4588021)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 4555255)) (.fork (leaf 136905641238713) (.fork (leaf 141303956185273) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))))) :=
  ⟨⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide))⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 4 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [122, 116, 92] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [128, 116, 92] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867))))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224768245) (leaf 141304224768221)))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 110] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4522493) (leaf 4588029)) (.fork (leaf 4432411) (leaf 141304224751857))) (.fork (.fork (leaf 141304224751841) (leaf 141304224751809)) (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1267728283084202655529647472768)))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277207680)) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 4522497)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4555265) (leaf 4588033)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1204243) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121)))))) :=
  ⟨⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 1 (by decide)),(Wedge.Fifth.gone h fit 2 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 8 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 15 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 17 (by decide)),⟨(Wedge.Fifth.gone h fit 18 (by decide)),(Wedge.Fifth.gone h fit 19 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 23 (by decide)),(Wedge.Fifth.gone h fit 27 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 29 (by decide)),⟨(Wedge.Fifth.gone h fit 30 (by decide)),(Wedge.Fifth.gone h fit 31 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841)))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 37 (by decide)),(Wedge.Fifth.gone h fit 38 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 39 (by decide)),⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(Wedge.Fifth.gone h fit 45 (by decide)),(Wedge.Fifth.gone h fit 46 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 47 (by decide)),⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 53 (by decide)),(Wedge.Fifth.gone h fit 54 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 55 (by decide)),⟨(Wedge.Fifth.gone h fit 57 (by decide)),(Wedge.Fifth.gone h fit 58 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 137998441078801) (leaf 138000991215671)))) (.fork (.fork (leaf 138003004481621) (leaf 9664815120)) (.fork (leaf 1138707) (.fork (leaf 12214951990) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13825564750)) (.fork (leaf 14362435670) (.fork (leaf 16107266160) (leaf 16644137080)))) (.fork (.fork (leaf 16912572540) (leaf 9663832080)) (.fork (leaf 10939924496) (.fork (leaf 98965710602256) (leaf 100065222246416)))))) :=
  ⟨⟨⟨⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 26 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 41 60 (by decide)),(jointC h 4 1 7 0 (by decide))⟩,⟨(jointC h 4 1 8 0 (by decide)),⟨(jointC h 4 1 26 0 (by decide)),(jointC h 4 1 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 38 0 (by decide))⟩,⟨(jointC h 4 1 42 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 61 0 (by decide)),(jointC h 7 0 8 0 (by decide))⟩,⟨(jointC h 7 0 16 1 (by decide)),⟨(jointC h 7 0 25 0 (by decide)),(jointC h 7 0 26 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 13087408144)) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 12885426195)))) (.fork (.fork (leaf 548883) (leaf 13422362643)) (.fork (leaf 13690830867) (.fork (leaf 13825064979) (leaf 14227767315)))))) :=
  ⟨⟨⟨⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩,⟨(jointC h 7 0 38 0 (by decide)),(jointC h 7 0 41 0 (by decide))⟩⟩,⟨⟨(jointC h 7 0 42 0 (by decide)),(jointC h 7 0 55 0 (by decide))⟩,⟨(jointC h 7 0 59 0 (by decide)),⟨(jointC h 7 0 61 0 (by decide)),(jointC h 8 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 8 0 16 0 (by decide)),(jointC h 8 0 16 1 (by decide))⟩,⟨(jointC h 8 0 25 0 (by decide)),⟨(jointC h 8 0 26 0 (by decide)),(jointC h 8 0 31 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 32 0 (by decide)),(jointC h 8 0 35 0 (by decide))⟩,⟨(jointC h 8 0 37 0 (by decide)),⟨(jointC h 8 0 38 0 (by decide)),(jointC h 8 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 15033171987)) (.fork (leaf 16107044883) (leaf 16643981331))) (.fork (.fork (leaf 16912449555) (leaf 105563317338136)) (.fork (leaf 136349643374616) (.fork (leaf 12886237248) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 15033720928) (.fork (leaf 16107462768) (leaf 16644333688)))) (.fork (.fork (leaf 16912769148) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 109963242962996) (leaf 113261777895476)))))) :=
  ⟨⟨⟨⟨(jointC h 8 0 42 0 (by decide)),(jointC h 8 0 47 0 (by decide))⟩,⟨(jointC h 8 0 55 0 (by decide)),(jointC h 8 0 59 0 (by decide))⟩⟩,⟨⟨(jointC h 8 0 61 0 (by decide)),(jointC h 11 0 31 0 (by decide))⟩,⟨(jointC h 11 0 59 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 16 0 38 0 (by decide)),(jointC h 16 1 38 0 (by decide))⟩,⟨(jointC h 16 1 47 0 (by decide)),⟨(jointC h 16 1 55 0 (by decide)),(jointC h 16 1 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩,⟨(jointC h 25 0 31 0 (by decide)),⟨(jointC h 25 0 35 0 (by decide)),(jointC h 25 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 123157382692916) (leaf 131953475846196))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 109963377180726) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (leaf 138550679928886) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336)))))) :=
  ⟨⟨⟨⟨(jointC h 25 0 41 0 (by decide)),(jointC h 25 0 42 0 (by decide))⟩,⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 25 0 59 0 (by decide)),(jointC h 25 0 61 0 (by decide))⟩,⟨(jointC h 26 0 31 0 (by decide)),⟨(jointC h 26 0 35 0 (by decide)),(jointC h 26 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩,⟨(jointC h 26 0 47 0 (by decide)),⟨(jointC h 26 0 55 0 (by decide)),(jointC h 26 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩,⟨(jointC h 31 0 35 0 (by decide)),⟨(jointC h 31 0 38 0 (by decide)),(jointC h 31 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 117660629778496) (leaf 123158187999296)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 15033983072) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 16913031292)) (.fork (leaf 116561655005256) (.fork (leaf 131954818023496) (leaf 136352864600136)))) (.fork (.fork (leaf 138551887888456) (leaf 138552156323916)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 123159127523406)))))) :=
  ⟨⟨⟨⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩,⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 32 1 35 0 (by decide)),(jointC h 32 0 38 0 (by decide))⟩,⟨(jointC h 32 1 38 0 (by decide)),⟨(jointC h 32 1 47 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 32 1 59 0 (by decide)),(jointC h 32 1 61 0 (by decide))⟩,⟨(jointC h 35 0 41 0 (by decide)),⟨(jointC h 35 0 55 0 (by decide)),(jointC h 35 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 61 0 (by decide)),(jointC h 37 0 61 0 (by decide))⟩,⟨(jointC h 38 0 41 0 (by decide)),⟨(jointC h 38 0 42 0 (by decide)),(jointC h 38 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 131955623329876))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 136353804124246) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 136355548954736) (leaf 138554572243056)))) (.fork (.fork (leaf 138555109113976) (leaf 2629771)) (.fork (leaf 2891915) (.fork (leaf 3088523) (leaf 3285131)))))) :=
  ⟨⟨⟨⟨(jointC h 38 0 55 0 (by decide)),(jointC h 38 0 59 0 (by decide))⟩,⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 55 0 (by decide))⟩⟩,⟨⟨(jointC h 41 0 59 0 (by decide)),(jointC h 41 0 61 0 (by decide))⟩,⟨(jointC h 42 0 55 0 (by decide)),⟨(jointC h 42 0 59 0 (by decide)),(jointC h 42 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(jointC h 47 0 55 0 (by decide)),(jointC h 47 0 59 0 (by decide))⟩,⟨(jointC h 47 0 61 0 (by decide)),⟨(jointC h 55 0 59 0 (by decide)),(jointC h 55 0 61 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 1 31 0 (by decide))⟩,⟨(endpointC h 4 1 47 0 (by decide)),⟨(endpointC h 4 1 59 0 (by decide)),(endpointC h 4 1 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3514507)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3743883) (leaf 3793035)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099))))) (.fork (.fork (.fork (leaf 18858770448) (leaf 20737818640)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 28522446864)))) (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 34159591440)))))) :=
  ⟨⟨⟨⟨(endpointC h 4 1 19 1 (by decide)),(endpointC h 4 1 21 1 (by decide))⟩,⟨(endpointC h 4 1 22 1 (by decide)),(endpointC h 4 1 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 4 1 35 1 (by decide)),(endpointC h 4 1 38 1 (by decide))⟩,⟨(endpointC h 4 1 47 1 (by decide)),⟨(endpointC h 4 1 55 1 (by decide)),(endpointC h 4 1 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 7 0 11 0 (by decide)),(endpointC h 7 0 25 0 (by decide))⟩,⟨(endpointC h 7 0 55 0 (by decide)),⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 31 1 (by decide)),(endpointC h 7 0 35 1 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 2236435) (leaf 2301971)) (.fork (leaf 2531347) (leaf 2547731))) (.fork (.fork (leaf 2629651) (leaf 2695187)) (.fork (leaf 2793491) (.fork (leaf 2809875) (leaf 2891795))))) (.fork (.fork (.fork (leaf 3022867) (leaf 3088403)) (.fork (leaf 3285011) (.fork (leaf 3481619) (leaf 3530771)))) (.fork (.fork (leaf 3678227) (leaf 3743763)) (.fork (leaf 3776531) (.fork (leaf 3940371) (leaf 4071443)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 7 0 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩,⟨(endpointC h 8 0 25 0 (by decide)),(endpointC h 8 0 26 0 (by decide))⟩⟩,⟨⟨(endpointC h 8 0 31 0 (by decide)),(endpointC h 8 0 35 0 (by decide))⟩,⟨(endpointC h 8 0 41 0 (by decide)),⟨(endpointC h 8 0 42 0 (by decide)),(endpointC h 8 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 8 0 55 0 (by decide)),(endpointC h 8 0 59 0 (by decide))⟩,⟨(endpointC h 8 0 7 1 (by decide)),⟨(endpointC h 8 0 19 1 (by decide)),(endpointC h 8 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 31 1 (by decide)),(endpointC h 8 0 35 1 (by decide))⟩,⟨(endpointC h 8 0 37 1 (by decide)),⟨(endpointC h 8 0 47 1 (by decide)),(endpointC h 8 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 4136979) (leaf 4169747)) (.fork (leaf 21543190552) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (leaf 2891939) (leaf 3023011)) (.fork (leaf 3285155) (.fork (leaf 3481763) (leaf 3514531))))) (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3842211)))) (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 4137123) (.fork (leaf 4169891) (leaf 18322194484)))))) :=
  ⟨⟨⟨⟨(endpointC h 8 0 59 1 (by decide)),(endpointC h 8 0 61 1 (by decide))⟩,⟨(endpointC h 11 0 31 0 (by decide)),⟨(endpointC h 16 0 31 0 (by decide)),(endpointC h 16 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 47 0 (by decide)),(endpointC h 16 1 55 0 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 19 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 1 55 1 (by decide))⟩,⟨(endpointC h 16 1 59 1 (by decide)),⟨(endpointC h 16 1 61 1 (by decide)),(endpointC h 25 0 7 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 23690903604)) (.fork (leaf 24764645428) (leaf 25301516340))) (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30670225460))))) (.fork (.fork (.fork (leaf 31072878644) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 34159886388)))) (.fork (.fork (leaf 18322210870) (leaf 21543436342)) (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 25301532726)))))) :=
  ⟨⟨⟨⟨(endpointC h 25 0 31 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 55 0 (by decide)),(endpointC h 25 0 59 0 (by decide))⟩⟩,⟨⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩,⟨(endpointC h 25 0 19 1 (by decide)),⟨(endpointC h 25 0 22 1 (by decide)),(endpointC h 25 0 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 25 0 38 1 (by decide)),(endpointC h 25 0 47 1 (by decide))⟩,⟨(endpointC h 25 0 55 1 (by decide)),⟨(endpointC h 25 0 59 1 (by decide)),(endpointC h 25 0 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 7 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩,⟨(endpointC h 26 0 47 0 (by decide)),⟨(endpointC h 26 0 55 0 (by decide)),(endpointC h 26 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 26912145462) (leaf 28522758198)) (.fork (leaf 28791193654) (leaf 30670241846))) (.fork (.fork (leaf 31072895030) (leaf 32280854582)) (.fork (leaf 33354596406) (.fork (leaf 33891467318) (leaf 34159902774))))) (.fork (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 22885695552)))) (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 26106921024) (leaf 26912227392)))))) :=
  ⟨⟨⟨⟨(endpointC h 26 0 7 1 (by decide)),(endpointC h 26 0 19 1 (by decide))⟩,⟨(endpointC h 26 0 21 1 (by decide)),(endpointC h 26 0 35 1 (by decide))⟩⟩,⟨⟨(endpointC h 26 0 38 1 (by decide)),(endpointC h 26 0 47 1 (by decide))⟩,⟨(endpointC h 26 0 55 1 (by decide)),⟨(endpointC h 26 0 59 1 (by decide)),(endpointC h 26 0 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 7 0 (by decide)),(endpointC h 31 0 11 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 41 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 47 0 (by decide)),(endpointC h 31 0 55 0 (by decide))⟩,⟨(endpointC h 31 0 59 0 (by decide)),⟨(endpointC h 31 0 1 1 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28522840128) (leaf 28791275584)) (.fork (leaf 28925493312) (leaf 29328146496))) (.fork (.fork (leaf 30670323776) (leaf 31072976960)) (.fork (leaf 31475630144) (.fork (leaf 31609847872) (leaf 32280936512))))) (.fork (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34159984704) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (leaf 2891971) (leaf 3088579)) (.fork (leaf 3285187) (.fork (leaf 3481795) (leaf 3530947)))))) :=
  ⟨⟨⟨⟨(endpointC h 31 0 19 1 (by decide)),(endpointC h 31 0 21 1 (by decide))⟩,⟨(endpointC h 31 0 22 1 (by decide)),(endpointC h 31 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 31 0 35 1 (by decide)),(endpointC h 31 0 38 1 (by decide))⟩,⟨(endpointC h 31 0 41 1 (by decide)),⟨(endpointC h 31 0 42 1 (by decide)),(endpointC h 31 0 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩,⟨(endpointC h 31 0 61 1 (by decide)),⟨(endpointC h 32 0 31 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 47 0 (by decide)),(endpointC h 32 1 59 0 (by decide))⟩,⟨(endpointC h 32 1 7 1 (by decide)),⟨(endpointC h 32 1 19 1 (by decide)),(endpointC h 32 1 22 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 3580099) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3793091)))) (.fork (.fork (leaf 3940547) (leaf 4071619)) (.fork (leaf 4137155) (.fork (leaf 4169923) (leaf 20738277448))))) (.fork (.fork (.fork (leaf 25301680200) (leaf 25570115656)) (.fork (leaf 28522905672) (.fork (leaf 32281002056) (leaf 33354743880)))) (.fork (.fork (leaf 33891614792) (leaf 34160050248)) (.fork (leaf 18859278414) (.fork (leaf 21543632974) (leaf 23691116622)))))) :=
  ⟨⟨⟨⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 47 1 (by decide)),(endpointC h 32 1 55 1 (by decide))⟩,⟨(endpointC h 32 1 59 1 (by decide)),⟨(endpointC h 32 1 61 1 (by decide)),(endpointC h 35 0 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 35 0 59 0 (by decide)),(endpointC h 35 0 61 0 (by decide))⟩,⟨(endpointC h 35 0 19 1 (by decide)),⟨(endpointC h 35 0 47 1 (by decide)),(endpointC h 35 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 35 0 59 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩,⟨(endpointC h 38 0 11 0 (by decide)),⟨(endpointC h 38 0 31 0 (by decide)),(endpointC h 38 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 26912342094) (leaf 28522954830))) (.fork (.fork (leaf 29328261198) (leaf 30670438478)) (.fork (leaf 31475744846) (.fork (leaf 32281051214) (leaf 33354793038))))) (.fork (.fork (.fork (leaf 34160099406) (leaf 21543682132)) (.fork (leaf 24764907604) (.fork (leaf 26912391252) (leaf 28523003988)))) (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 34160148564) (.fork (leaf 18322473046) (leaf 21543698518)))))) :=
  ⟨⟨⟨⟨(endpointC h 38 0 59 0 (by decide)),(endpointC h 38 0 61 0 (by decide))⟩,⟨(endpointC h 38 0 7 1 (by decide)),(endpointC h 38 0 19 1 (by decide))⟩⟩,⟨⟨(endpointC h 38 0 25 1 (by decide)),(endpointC h 38 0 35 1 (by decide))⟩,⟨(endpointC h 38 0 41 1 (by decide)),⟨(endpointC h 38 0 47 1 (by decide)),(endpointC h 38 0 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 38 0 61 1 (by decide)),(endpointC h 41 0 31 0 (by decide))⟩,⟨(endpointC h 41 0 55 0 (by decide)),⟨(endpointC h 41 0 7 1 (by decide)),(endpointC h 41 0 19 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 47 1 (by decide)),(endpointC h 41 0 55 1 (by decide))⟩,⟨(endpointC h 41 0 61 1 (by decide)),⟨(endpointC h 42 0 7 0 (by decide)),(endpointC h 42 0 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 25301794902) (leaf 26912407638)) (.fork (leaf 28523020374) (leaf 28925673558))) (.fork (.fork (leaf 32281116758) (leaf 33354858582)) (.fork (leaf 21543780448) (.fork (leaf 25301876832) (leaf 28523102304))))) (.fork (.fork (.fork (leaf 28925755488) (leaf 34160246880)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 20738605168)))) (.fork (.fork (leaf 21543911536) (leaf 23691395184)) (.fork (leaf 25302007920) (.fork (leaf 26107314288) (leaf 26912620656)))))) :=
  ⟨⟨⟨⟨(endpointC h 42 0 59 0 (by decide)),(endpointC h 42 0 7 1 (by decide))⟩,⟨(endpointC h 42 0 19 1 (by decide)),(endpointC h 42 0 22 1 (by decide))⟩⟩,⟨⟨(endpointC h 42 0 47 1 (by decide)),(endpointC h 42 0 55 1 (by decide))⟩,⟨(endpointC h 47 0 31 0 (by decide)),⟨(endpointC h 47 0 59 0 (by decide)),(endpointC h 47 0 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 47 0 22 1 (by decide)),(endpointC h 47 0 61 1 (by decide))⟩,⟨(endpointC h 55 0 7 0 (by decide)),⟨(endpointC h 55 0 11 0 (by decide)),(endpointC h 55 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 31 0 (by decide)),(endpointC h 55 0 47 0 (by decide))⟩,⟨(endpointC h 55 0 59 0 (by decide)),⟨(endpointC h 55 0 1 1 (by decide)),(endpointC h 55 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28523233392) (leaf 28791668848)) (.fork (leaf 28925886576) (leaf 29328539760))) (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 31476023408) (.fork (leaf 32281329776) (leaf 32549765232))))) (.fork (.fork (.fork (leaf 33891942512) (leaf 34160377968)) (.fork (leaf 18322751608) (.fork (leaf 18859622520) (leaf 20738670712)))) (.fork (.fork (leaf 21543977080) (leaf 23020372088)) (.fork (leaf 23691460728) (.fork (leaf 24765202552) (leaf 26912686200)))))) :=
  ⟨⟨⟨⟨(endpointC h 55 0 19 1 (by decide)),(endpointC h 55 0 21 1 (by decide))⟩,⟨(endpointC h 55 0 22 1 (by decide)),(endpointC h 55 0 25 1 (by decide))⟩⟩,⟨⟨(endpointC h 55 0 31 1 (by decide)),(endpointC h 55 0 35 1 (by decide))⟩,⟨(endpointC h 55 0 41 1 (by decide)),⟨(endpointC h 55 0 47 1 (by decide)),(endpointC h 55 0 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩,⟨(endpointC h 59 0 7 0 (by decide)),⟨(endpointC h 59 0 11 0 (by decide)),(endpointC h 59 0 25 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 31 0 (by decide)),(endpointC h 59 0 42 0 (by decide))⟩,⟨(endpointC h 59 0 47 0 (by decide)),⟨(endpointC h 59 0 55 0 (by decide)),(endpointC h 59 0 7 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 29328605304) (.fork (leaf 32281395320) (leaf 33355137144)))) (.fork (.fork (leaf 34160443512) (leaf 18859655292)) (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 22080880764))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 26912718972) (.fork (leaf 28523331708) (leaf 28925984892)))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33355169916)))))) :=
  ⟨⟨⟨⟨(endpointC h 59 0 19 1 (by decide)),(endpointC h 59 0 22 1 (by decide))⟩,⟨(endpointC h 59 0 25 1 (by decide)),⟨(endpointC h 59 0 47 1 (by decide)),(endpointC h 59 0 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 61 1 (by decide)),(endpointC h 61 0 11 0 (by decide))⟩,⟨(endpointC h 61 0 25 0 (by decide)),⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(endpointC h 61 0 55 0 (by decide)),(endpointC h 61 0 59 0 (by decide))⟩,⟨(endpointC h 61 0 7 1 (by decide)),⟨(endpointC h 61 0 19 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 31 1 (by decide)),(endpointC h 61 0 35 1 (by decide))⟩,⟨(endpointC h 61 0 38 1 (by decide)),⟨(endpointC h 61 0 47 1 (by decide)),(endpointC h 61 0 55 1 (by decide))⟩⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72019286728707) (leaf 72019286745091)) (.fork (leaf 4268551) (leaf 37933755179011))) (.fork (.fork (leaf 13745036271623) (leaf 22541666230281)) (.fork (leaf 40133852274697) (.fork (leaf 18143619719177) (leaf 48933166587913))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 41233498071043)) (.fork (leaf 42334217707533) (.fork (leaf 668530540958600925356459376646) (leaf 44535522664463)))) (.fork (.fork (leaf 4210959) (leaf 79715733987337)) (.fork (leaf 79720028971017) (.fork (leaf 673482905652448238364382035976) (leaf 673482905652448238364382052360)))))) (.fork (.fork (.fork (.fork (leaf 673482905652448238364382052364) (leaf 673482905652376172523805573128)) (.fork (leaf 673482904471784551806394269704) (leaf 4309265))) (.fork (.fork (leaf 4342033) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 46732801155093) (leaf 48933971894293)) (.fork (leaf 47832447000599) (.fork (leaf 31339772583959) (leaf 48934106112023)))) (.fork (.fork (leaf 48930482233353) (leaf 693292364427837485998026162184)) (.fork (leaf 693292364427837485998026178568) (.fork (leaf 693292364427837482149534138376) (leaf 693292364427837485998026178580))))))) (.fork (.fork (.fork (.fork (.fork (leaf 693292364427729395758477246472) (leaf 693292363247137775041065943048)) (.fork (leaf 35737953378329) (leaf 53332286906393))) (.fork (.fork (leaf 66526426636313) (leaf 4260121)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 85214097530899))))) (.fork (.fork (.fork (leaf 85218258280467) (leaf 51129237069845)) (.fork (leaf 35736342700049) (.fork (leaf 53328528744465) (leaf 53330676293657)))) (.fork (.fork (leaf 53330676293649) (leaf 29140078370853)) (.fork (leaf 55528894341157) (.fork (leaf 727958917284660587363893002246) (leaf 31339772715047)))))) (.fork (.fork (.fork (.fork (leaf 4374823) (leaf 95111044505637)) (.fork (leaf 95111849844781) (leaf 95111044505613))) (.fork (.fork (leaf 95115071070253) (leaf 95111849812005)) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) (.fork (.fork (.fork (leaf 95115071037453) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337)))) (.fork (.fork (leaf 63225610018867) (leaf 31339772813363)) (.fork (leaf 762625470141591779518863147028) (.fork (leaf 762625470141591777869394378772) (leaf 762625470141573763470884896788)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 762625470141591779518863261716) (leaf 762625468075538427215415115796)) (.fork (leaf 66528305684533) (leaf 4243765))) (.fork (.fork (leaf 4358453) (leaf 4374837)) (.fork (leaf 65424633258007) (.fork (leaf 767577834835439090877182820374) (leaf 767577834835439091427274178582))))) (.fork (.fork (.fork (leaf 767577834835412069279418597398) (leaf 767577834835439091427274276886)) (.fork (leaf 767577832769376733023948816406) (.fork (leaf 35738356228151) (leaf 66528439902263)))) (.fork (.fork (leaf 4210999) (leaf 35737953558581)) (.fork (leaf 31339772813337) (.fork (leaf 66524279136309) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 66524279136281)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 35737953443865))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 66524279021593)) (.fork (leaf 35738221977645) (.fork (leaf 68723839311917) (leaf 68723570810925)))) (.fork (.fork (leaf 69823350956087) (leaf 70927023349823)) (.fork (leaf 792339658304644127970357018656) (.fork (leaf 792339658304644129069868646432) (leaf 792339658304644129070137081888))))))) (.fork (.fork (.fork (.fork (.fork (leaf 792339658304644129070137147424) (leaf 792339658304644129070137147440)) (.fork (leaf 792339655980340863884071403552) (leaf 4227393))) (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4374849))))) (.fork (.fork (.fork (leaf 4399639) (leaf 54430456635395)) (.fork (leaf 54430859288579) (.fork (leaf 46734412161093) (leaf 802244386511778662864833232900)))) (.fork (.fork (leaf 44535388905541) (leaf 4276549)) (.fork (leaf 4342085) (.fork (leaf 47834058006599) (leaf 44535523123271)))))) (.fork (.fork (.fork (.fork (leaf 44535120453641) (leaf 57729259986953)) (.fork (leaf 57729259970569) (.fork (leaf 48933703852041) (leaf 812149115899509319876720754696)))) (.fork (.fork (leaf 812149115899509319876720771080) (leaf 812149115899509316028228730888)) (.fork (leaf 66527500640329) (.fork (leaf 4309321) (leaf 4342089))))) (.fork (.fork (.fork (leaf 817101480593356630685620125706) (leaf 4211019)) (.fork (leaf 822053845287203942044074016780) (.fork (leaf 822053845287203943693542834188) (leaf 4243789)))) (.fork (.fork (leaf 4342093) (leaf 827006209390692394298373619726)) (.fork (leaf 53332689952847) (.fork (leaf 62129856716879) (leaf 69826438225999))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 53331750412361) (leaf 62127843434569))) (.fork (.fork (leaf 44535523123217) (leaf 53331750412305)) (.fork (leaf 53331750395977) (.fork (leaf 62127843418185) (leaf 44535388905489))))) (.fork (.fork (.fork (leaf 62128917192781) (leaf 53331750395921)) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 53331750363153)))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 831958574084535202057401466896) (.fork (leaf 831958574674898568059919368264) (leaf 4309329)))))) (.fork (.fork (.fork (.fork (leaf 4342097) (leaf 841863304062539150880236142612)) (.fork (leaf 841863304062557166928214507540) (leaf 53332555800661))) (.fork (.fork (leaf 66528305946709) (leaf 4342101)) (.fork (leaf 846815668756404478286534066198) (.fork (leaf 846815668756404478836625424406) (leaf 846815668756377456688769843222))))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 53332287348821)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 53332287332425))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 52233044189211) (leaf 67626072629275)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 68725987057741)))) (.fork (.fork (leaf 68725718556749) (leaf 861672762837914890463374573596)) (.fork (leaf 861672762837928402911926779932) (.fork (leaf 4227421) (leaf 4292957)))))) (.fork (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701903)) (.fork (leaf 69825498701855) (.fork (leaf 69825364418639) (leaf 70927023611999)))) (.fork (.fork (leaf 871577492225609515379708264480) (leaf 871577492225609516479219892256)) (.fork (leaf 871577492225609516479488327712) (.fork (leaf 871577492225609516479488393248) (leaf 871577491081897872010833952800))))) (.fork (.fork (.fork (leaf 871577492225609516479488393296) (leaf 4227425)) (.fork (leaf 4260193) (.fork (leaf 4292961) (leaf 4342113)))) (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 124801482793059) (.fork (leaf 876496006111077417330701516834) (leaf 4211043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4391267) (leaf 57731139264581))) (.fork (.fork (leaf 57731139264549) (leaf 65428391780451)) (.fork (leaf 66528037642343) (.fork (leaf 66527500754985) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 891386950410734484999132217384)))) (.fork (.fork (leaf 891386950410734484999266435112) (leaf 891386950115555052973120356392)) (.fork (leaf 70926621089897) (.fork (leaf 4276585) (leaf 4391273)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 62129722712109)) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 68726792233005)) (.fork (leaf 69826572574827) (.fork (leaf 62129856929871) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 70927023743087)) (.fork (leaf 911196409186092209084383756336) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4334095)) (.fork (leaf 65428794531939) (.fork (leaf 68727597867123) (leaf 66528306159701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727597867109)) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440148023) (leaf 69826975031351)))) (.fork (.fork (leaf 70927023808631) (leaf 931005867666333555936184696888)) (.fork (leaf 931005867666333557035696324664) (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)))))) (.fork (.fork (.fork (.fork (leaf 931005867666333557036501762104) (leaf 931005867666333557036501762136)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4301323)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 69827377979507) (.fork (leaf 69827377979499) (leaf 137997233135739))))) (.fork (.fork (.fork (leaf 70927023841403) (leaf 940910596906454227163330347068)) (.fork (leaf 4243837) (.fork (leaf 4268551) (leaf 4391293)))) (.fork (.fork (leaf 70927023825015) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663423)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826975227999) (leaf 69826975227967)) (.fork (leaf 69826438225983) (leaf 4235779))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841377)) (.fork (leaf 70927023841345) (.fork (leaf 70927023808625) (leaf 70927023808609))))) (.fork (.fork (.fork (leaf 70927023808577) (leaf 70927023743073)) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926621089889)))))) (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (leaf 955748349207967563039883952259))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4571523) (leaf 77524764762243)))) (.fork (.fork (leaf 108311090339971) (leaf 960700713901814876047806603268)) (.fork (leaf 4473221) (.fork (leaf 78624276406403) (leaf 91818415939715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 109412615250051))) (.fork (.fork (leaf 965653078595662189055595044870) (leaf 4407687)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110512261111943))))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110512261111941) (.fork (leaf 110512261177481) (leaf 970605442699177659059233914888)))) (.fork (.fork (leaf 128106594902153) (leaf 4456841)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))))) (.fork (.fork (.fork (.fork (leaf 111610833232003) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112711552868493) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 113811198713999))))) (.fork (.fork (.fork (leaf 113811198697607) (leaf 114912857825423)) (.fork (leaf 131405532487823) (.fork (leaf 79724190703633) (leaf 88520417992721)))) (.fork (.fork (leaf 88520417976457) (leaf 88520417943569)) (.fork (leaf 97317584773137) (.fork (leaf 990414902064898750246514917392) (leaf 990414902064898750246649135120)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288)) (.fork (leaf 990414901474535384244131266576) (leaf 990405230067978467210733617168))) (.fork (.fork (leaf 990414902064898750246649168008) (leaf 123709085196433)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))) (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4571537) (.fork (leaf 117110136283269) (leaf 1000319631452557349114944307220)))) (.fork (.fork (leaf 1000319630567095617528907464724) (leaf 1000309959160538700495509815316)) (.fork (leaf 134704470073493) (.fork (leaf 4424085) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4522389)) (.fork (leaf 1005271996146404661023355322390) (leaf 4407703))) (.fork (.fork (leaf 87421711769627) (leaf 120407194820635)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4571547)) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 103914654638235)))) (.fork (.fork (leaf 121506840682651) (leaf 88521357615247)) (.fork (leaf 105014166282395) (.fork (leaf 122606352326811) (leaf 122606218076303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 106113677910161)) (.fork (leaf 123705863954577) (leaf 123708011454623))) (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 1030033819615609697566438064160))))) (.fork (.fork (.fork (leaf 1030033819615609698665949691936) (leaf 1030033818471898054197563752480)) (.fork (leaf 1030024147065341137164166103072) (.fork (leaf 141302345244833) (leaf 4424097)))) (.fork (.fork (leaf 4456865) (leaf 4489633)) (.fork (leaf 4522401) (.fork (leaf 4571553) (leaf 124805644050563)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (.fork (leaf 100617059360903) (leaf 101717107876007)))) (.fork (.fork (leaf 128105521160359) (leaf 128104447402121)) (.fork (leaf 128105521160357) (.fork (leaf 1049843277800734667185862017064) (leaf 1049843277800734667185996234792))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1049843277800703140339202981928) (leaf 1049843277505555235159850156072)) (.fork (leaf 1049843277800734667185996464168) (leaf 1049828770395719859609753681960))) (.fork (.fork (leaf 136904835539113) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4555177) (leaf 4571561)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 97318390292525)))) (.fork (.fork (leaf 95119232770093) (leaf 103915460059181)) (.fork (leaf 95119232573485) (.fork (leaf 130303739125805) (leaf 97318390243373)))))) (.fork (.fork (.fork (.fork (leaf 103915728511021) (leaf 97318390046765)) (.fork (leaf 130304007577645) (leaf 103915460010029))) (.fork (.fork (leaf 95118829920301) (leaf 130303739076653)) (.fork (leaf 103915459813421) (.fork (leaf 130304812884013) (leaf 130303738880045))))) (.fork (.fork (.fork (leaf 1059748007188411278803332268172) (leaf 4489645)) (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4571565)))) (.fork (.fork (leaf 96218744414351) (leaf 105015105904783)) (.fork (leaf 131403384971407) (.fork (leaf 131404458746023) (leaf 131403384938639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882245078263190896686) (leaf 1064700371882249584611597336622)) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))) (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 1064700371882249584611865968782) (.fork (leaf 4407727) (leaf 4489647))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 106114751783085)) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 106114751766697)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297)))))) (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 1079557465668652625654730358836)) (.fork (leaf 1079557465668652625655670014004) (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4522421)) (.fork (leaf 105015777091735) (.fork (leaf 135802505322663) (leaf 105015642742839))))) (.fork (.fork (.fork (leaf 1084509830362490931464203714614) (leaf 106115691389111)) (.fork (leaf 4522423) (.fork (leaf 106115288719541) (leaf 101717107974313)))) (.fork (.fork (leaf 136901614297269) (leaf 106115288719529)) (.fork (leaf 136901614297257) (.fork (leaf 106115288703145) (leaf 136902151184565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136901614280873) (leaf 136902151184553)) (.fork (leaf 1089462195056333739223231430712) (leaf 4473273))) (.fork (.fork (leaf 105015911276699) (leaf 138001528610971)) (.fork (leaf 106115557187757) (.fork (leaf 139100906021037) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139100905971885) (.fork (leaf 139100905906333) (leaf 106115691405495)))) (.fork (.fork (leaf 106115691405487) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 105015911309487)))))) (.fork (.fork (.fork (.fork (leaf 105015642808479) (leaf 106115691389089)) (.fork (leaf 141300197744801) (leaf 106115557171361))) (.fork (.fork (leaf 141300197728417) (leaf 141300197695649)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776))))) (.fork (.fork (.fork (leaf 1109271653573455062324326170688) (leaf 1109271653573455062324326301760)) (.fork (leaf 1109252612881106658073752371264) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4571585) (leaf 4596271)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 114912724066501) (leaf 119311307448517))))) (.fork (.fork (.fork (leaf 121510330736837) (leaf 4424133)) (.fork (leaf 4473285) (.fork (leaf 4538821) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 118210990497927) (.fork (leaf 1124119076801887445271303995462) (leaf 114912858284231)))))) (.fork (.fork (.fork (.fork (leaf 119311441666247) (leaf 4587975)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 128107668906181)))) (.fork (.fork (leaf 119310502109321) (leaf 128106595131529)) (.fork (leaf 128107668906121) (.fork (leaf 1129071441495734758279226654792) (leaf 1129071441495734758279360872520))))) (.fork (.fork (.fork (leaf 1129071441495703231432567619656) (leaf 1129071441200555326253214793800)) (.fork (leaf 1129066605497276867736515969096) (.fork (leaf 1129071441495734758279361364040) (leaf 132506789224649)))) (.fork (.fork (leaf 136904835801289) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (leaf 129206509478091))) (.fork (.fork (leaf 1134023806189564056888371396682) (leaf 114912858317003)) (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4506059) (leaf 4538827)) (.fork (leaf 4587979) (.fork (leaf 121509793849541) (leaf 1138976170883411369896294056012)))) (.fork (.fork (leaf 1138976170883397857448144502860) (leaf 1138976170883411369896696709196)) (.fork (leaf 1138976170440675999679115264076) (.fork (leaf 1138971334737397541162416439372) (leaf 1138976170883411369896697167948)))))) (.fork (.fork (.fork (.fork (leaf 4506061) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 122609439662223) (.fork (leaf 1143928535577245169356555534414) (leaf 1143928535577249675704961974350))))) (.fork (.fork (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)) (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839)))) (.fork (.fork (leaf 4407759) (leaf 4587983)) (.fork (leaf 114912858317001) (.fork (leaf 123709085573325) (leaf 132505178595533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114912858316945) (leaf 123709085573321)) (.fork (leaf 132505178595529) (leaf 114912858284177))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 123709085556937) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737)))) (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (.fork (leaf 120410953392339) (leaf 133605092925651)))))) (.fork (.fork (.fork (.fork (leaf 1153833264669805403740172337234) (leaf 4522451)) (.fork (leaf 1158785629363652716748094996564) (.fork (leaf 1158778375661147563935220793428) (leaf 1158785629363652716749034913876)))) (.fork (.fork (leaf 136905641107669) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4522453) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 1163737994057491022557568221270)) (.fork (leaf 123710025179351) (.fork (leaf 136905775325399) (leaf 123709622509781)))) (.fork (.fork (leaf 119311441764553) (leaf 123709622509769)) (.fork (leaf 136904298930391) (.fork (leaf 136903762043081) (leaf 123709622493385)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136903762026697)) (.fork (leaf 136904298930377) (leaf 122610379350171))) (.fork (.fork (leaf 138003542139035) (leaf 122610245001371)) (.fork (leaf 138003676356763) (.fork (leaf 120410684874907) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 123709890977997) (leaf 139103322218715)) (.fork (leaf 139103053766861) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103053717709) (.fork (leaf 1178595087991454503742496538716) (leaf 4424157)))))) (.fork (.fork (.fork (.fork (leaf 123710025195735) (leaf 123710025195727)) (.fork (leaf 123710025162959) (leaf 123710025097375))) (.fork (.fork (leaf 1183547452574598831010953281630) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 141302345490649) (leaf 123710025179297))))) (.fork (.fork (.fork (leaf 141302345490593) (leaf 123709890961569)) (.fork (leaf 123709890896033) (.fork (leaf 141302345474209) (leaf 141302345441441)))) (.fork (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)) (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1188499817268455153417691201632) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4563499) (.fork (leaf 4588001) (leaf 127008828317795))))) (.fork (.fork (.fork (leaf 127008828055651) (leaf 129207851311203)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 4407779) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676)))))) (.fork (.fork (.fork (.fork (leaf 4588005) (leaf 135805190037703)) (.fork (leaf 127008828350631) (.fork (leaf 132506789404841) (leaf 128108608430249)))) (.fork (.fork (leaf 132506789388457) (leaf 128108474212521)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 1208304440598833875863278780520)) (.fork (leaf 4588009) (.fork (leaf 138004750229731) (leaf 131407411962059)))) (.fork (.fork (leaf 138004481728715) (leaf 129207851638955)) (.fork (leaf 130307900154029) (.fork (leaf 132507057823917) (leaf 139104396091565))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058031) (leaf 132507191861423)) (.fork (leaf 131407411798191) (.fork (leaf 131407143362735) (leaf 141303419347177))))) (.fork (.fork (.fork (leaf 1228113899115946189564484649072) (leaf 1228113899115955198962762645616)) (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 4424177)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4530727) (.fork (leaf 4555249) (leaf 4588017)))))) (.fork (.fork (.fork (.fork (leaf 135806129692899) (leaf 138005152948451)) (.fork (leaf 134706483716275) (leaf 138005018599635))) (.fork (.fork (leaf 138005018599603) (leaf 139104933028083)) (.fork (leaf 136905641320661) (.fork (leaf 139104664576213) (leaf 139104664576181))))) (.fork (.fork (.fork (leaf 134706483601589) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 1238016210652010589123188785268))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983604852)) (.fork (leaf 4424181) (leaf 4473333))) (.fork (.fork (leaf 4522485) (leaf 4588021)) (.fork (leaf 136905775538359) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 1242968575345848894931856703606) (leaf 4555255)) (.fork (leaf 136905641238713) (.fork (leaf 141303956185273) (leaf 1247920940039696207939779362936)))) (.fork (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432)) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4588025) (leaf 139105067229403)) (.fork (leaf 139105067229371) (.fork (leaf 139105067229307) (leaf 139105067163867))))) (.fork (.fork (.fork (leaf 139105067163771) (leaf 139105067032699)) (.fork (leaf 139105066770555) (.fork (leaf 141304224768245) (leaf 141304224768221)))) (.fork (.fork (leaf 1257824460501553204927940493436) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4465183) (leaf 4489725)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522493) (leaf 4588029)) (.fork (leaf 4432411) (leaf 141304224751857))) (.fork (.fork (leaf 141304224751841) (leaf 141304224751809)) (.fork (leaf 141304224686305) (.fork (leaf 141304224686273) (leaf 141304224555201))))) (.fork (.fork (.fork (leaf 141303956250849) (leaf 141303956250817)) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1267728283084202655529647472768)))) (.fork (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277207680)) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 4522497)))))) (.fork (.fork (.fork (.fork (leaf 4555265) (leaf 4588033)) (.fork (leaf 1089541) (leaf 1105927))) (.fork (.fork (leaf 1122313) (leaf 1155085)) (.fork (leaf 1171471) (.fork (leaf 1204243) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1318945)) (.fork (leaf 1351717) (.fork (leaf 1368103) (leaf 1384489)))) (.fork (.fork (leaf 1450033) (leaf 1515577)) (.fork (leaf 1548349) (.fork (leaf 1564735) (leaf 1581121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 1630279)) (.fork (leaf 1646665) (leaf 1663051))) (.fork (.fork (leaf 1679437) (leaf 1695823)) (.fork (leaf 1712209) (.fork (leaf 1728595) (leaf 1777753))))) (.fork (.fork (.fork (leaf 1810525) (leaf 1826911)) (.fork (leaf 1843297) (.fork (leaf 1876069) (leaf 1908841)))) (.fork (.fork (leaf 1941613) (leaf 1957999)) (.fork (leaf 1974385) (.fork (leaf 2007157) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 2072701)) (.fork (leaf 2105473) (.fork (leaf 137998441078801) (leaf 138000991215671)))) (.fork (.fork (leaf 138003004481621) (leaf 9664815120)) (.fork (leaf 1138707) (.fork (leaf 12214951990) (leaf 12886040640))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13825564750)) (.fork (leaf 14362435670) (.fork (leaf 16107266160) (leaf 16644137080)))) (.fork (.fork (leaf 16912572540) (leaf 9663832080)) (.fork (leaf 10939924496) (.fork (leaf 98965710602256) (leaf 100065222246416)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 105562780467216) (leaf 13087408144)) (.fork (leaf 113259361976336) (leaf 116557896908816))) (.fork (.fork (leaf 117657408552976) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 12885426195)))) (.fork (.fork (leaf 548883) (leaf 13422362643)) (.fork (leaf 13690830867) (.fork (leaf 13825064979) (leaf 14227767315)))))) (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 15033171987)) (.fork (leaf 16107044883) (leaf 16643981331))) (.fork (.fork (leaf 16912449555) (leaf 105563317338136)) (.fork (leaf 136349643374616) (.fork (leaf 12886237248) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 15033720928) (.fork (leaf 16107462768) (leaf 16644333688)))) (.fork (.fork (leaf 16912769148) (leaf 100067638165556)) (.fork (leaf 105565196386356) (.fork (leaf 109963242962996) (leaf 113261777895476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 123157382692916) (leaf 131953475846196))) (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 105565330604086) (.fork (leaf 109963377180726) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 116560447045686) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 131953610063926) (leaf 136351656640566)))) (.fork (.fork (leaf 138550679928886) (leaf 13087801408)) (.fork (leaf 109964048269376) (.fork (leaf 113262583201856) (leaf 116561118134336)))))) (.fork (.fork (.fork (.fork (leaf 117660629778496) (leaf 123158187999296)) (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536)))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 15033983072) (leaf 16107724912))))) (.fork (.fork (.fork (leaf 16644595832) (leaf 16913031292)) (.fork (leaf 116561655005256) (.fork (leaf 131954818023496) (leaf 136352864600136)))) (.fork (.fork (leaf 138551887888456) (leaf 138552156323916)) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 123159127523406)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131955220676686) (leaf 136353267253326)) (.fork (leaf 138552290541646) (leaf 131955623329876))) (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 131955757547606) (.fork (leaf 136353804124246) (leaf 138552827412566))))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 136355548954736) (leaf 138554572243056)))) (.fork (.fork (leaf 138555109113976) (leaf 2629771)) (.fork (leaf 2891915) (.fork (leaf 3088523) (leaf 3285131)))))) (.fork (.fork (.fork (.fork (leaf 3481739) (leaf 3514507)) (.fork (leaf 3530891) (leaf 3580043))) (.fork (.fork (leaf 3743883) (leaf 3793035)) (.fork (leaf 3940491) (.fork (leaf 4071563) (leaf 4137099))))) (.fork (.fork (.fork (leaf 18858770448) (leaf 20737818640)) (.fork (leaf 24764350480) (.fork (leaf 25301221392) (leaf 28522446864)))) (.fork (.fork (leaf 30133059600) (leaf 30669930512)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 34159591440))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2236435) (leaf 2301971)) (.fork (leaf 2531347) (leaf 2547731))) (.fork (.fork (leaf 2629651) (leaf 2695187)) (.fork (leaf 2793491) (.fork (leaf 2809875) (leaf 2891795))))) (.fork (.fork (.fork (leaf 3022867) (leaf 3088403)) (.fork (leaf 3285011) (.fork (leaf 3481619) (leaf 3530771)))) (.fork (.fork (leaf 3678227) (leaf 3743763)) (.fork (leaf 3776531) (.fork (leaf 3940371) (leaf 4071443)))))) (.fork (.fork (.fork (.fork (leaf 4136979) (leaf 4169747)) (.fork (leaf 21543190552) (.fork (leaf 2629667) (leaf 2629795)))) (.fork (.fork (leaf 2891939) (leaf 3023011)) (.fork (leaf 3285155) (.fork (leaf 3481763) (leaf 3514531))))) (.fork (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3842211)))) (.fork (.fork (leaf 3940515) (leaf 4071587)) (.fork (leaf 4137123) (.fork (leaf 4169891) (leaf 18322194484))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 21543419956) (leaf 23690903604)) (.fork (leaf 24764645428) (leaf 25301516340))) (.fork (.fork (leaf 25569951796) (leaf 26912129076)) (.fork (leaf 28522741812) (.fork (leaf 28925394996) (leaf 30670225460))))) (.fork (.fork (.fork (leaf 31072878644) (leaf 32280838196)) (.fork (leaf 33354580020) (.fork (leaf 33891450932) (leaf 34159886388)))) (.fork (.fork (leaf 18322210870) (leaf 21543436342)) (.fork (leaf 23690919990) (.fork (leaf 24764661814) (leaf 25301532726)))))) (.fork (.fork (.fork (.fork (leaf 26912145462) (leaf 28522758198)) (.fork (leaf 28791193654) (leaf 30670241846))) (.fork (.fork (leaf 31072895030) (leaf 32280854582)) (.fork (leaf 33354596406) (.fork (leaf 33891467318) (leaf 34159902774))))) (.fork (.fork (.fork (leaf 18322292800) (leaf 18859163712)) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 22885695552)))) (.fork (.fork (leaf 23691001920) (leaf 24764743744)) (.fork (leaf 25301614656) (.fork (leaf 26106921024) (leaf 26912227392))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28522840128) (leaf 28791275584)) (.fork (leaf 28925493312) (leaf 29328146496))) (.fork (.fork (leaf 30670323776) (leaf 31072976960)) (.fork (leaf 31475630144) (.fork (leaf 31609847872) (leaf 32280936512))))) (.fork (.fork (.fork (leaf 33354678336) (leaf 33891549248)) (.fork (leaf 34159984704) (.fork (leaf 2629699) (leaf 2629827)))) (.fork (.fork (leaf 2891971) (leaf 3088579)) (.fork (leaf 3285187) (.fork (leaf 3481795) (leaf 3530947)))))) (.fork (.fork (.fork (.fork (leaf 3580099) (leaf 3678403)) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3793091)))) (.fork (.fork (leaf 3940547) (leaf 4071619)) (.fork (leaf 4137155) (.fork (leaf 4169923) (leaf 20738277448))))) (.fork (.fork (.fork (leaf 25301680200) (leaf 25570115656)) (.fork (leaf 28522905672) (.fork (leaf 32281002056) (leaf 33354743880)))) (.fork (.fork (leaf 33891614792) (leaf 34160050248)) (.fork (leaf 18859278414) (.fork (leaf 21543632974) (leaf 23691116622)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25301729358) (leaf 25570164814)) (.fork (leaf 26912342094) (leaf 28522954830))) (.fork (.fork (leaf 29328261198) (leaf 30670438478)) (.fork (leaf 31475744846) (.fork (leaf 32281051214) (leaf 33354793038))))) (.fork (.fork (.fork (leaf 34160099406) (leaf 21543682132)) (.fork (leaf 24764907604) (.fork (leaf 26912391252) (leaf 28523003988)))) (.fork (.fork (leaf 32281100372) (leaf 33354842196)) (.fork (leaf 34160148564) (.fork (leaf 18322473046) (leaf 21543698518)))))) (.fork (.fork (.fork (.fork (leaf 25301794902) (leaf 26912407638)) (.fork (leaf 28523020374) (leaf 28925673558))) (.fork (.fork (leaf 32281116758) (leaf 33354858582)) (.fork (leaf 21543780448) (.fork (leaf 25301876832) (leaf 28523102304))))) (.fork (.fork (.fork (leaf 28925755488) (leaf 34160246880)) (.fork (leaf 18322686064) (.fork (leaf 18859556976) (leaf 20738605168)))) (.fork (.fork (leaf 21543911536) (leaf 23691395184)) (.fork (leaf 25302007920) (.fork (leaf 26107314288) (leaf 26912620656))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28523233392) (leaf 28791668848)) (.fork (leaf 28925886576) (leaf 29328539760))) (.fork (.fork (leaf 30133846128) (leaf 30670717040)) (.fork (leaf 31476023408) (.fork (leaf 32281329776) (leaf 32549765232))))) (.fork (.fork (.fork (leaf 33891942512) (leaf 34160377968)) (.fork (leaf 18322751608) (.fork (leaf 18859622520) (leaf 20738670712)))) (.fork (.fork (leaf 21543977080) (leaf 23020372088)) (.fork (leaf 23691460728) (.fork (leaf 24765202552) (leaf 26912686200)))))) (.fork (.fork (.fork (.fork (leaf 28523298936) (leaf 28925952120)) (.fork (leaf 29328605304) (.fork (leaf 32281395320) (leaf 33355137144)))) (.fork (.fork (leaf 34160443512) (leaf 18859655292)) (.fork (leaf 20738703484) (.fork (leaf 21544009852) (leaf 22080880764))))) (.fork (.fork (.fork (leaf 24765235324) (leaf 25302106236)) (.fork (leaf 26912718972) (.fork (leaf 28523331708) (leaf 28925984892)))) (.fork (.fork (leaf 30133944444) (leaf 30670815356)) (.fork (leaf 31073468540) (.fork (leaf 32281428092) (leaf 33355169916))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨bLLLLLL h sub fit,bLLLLLR h sub fit⟩,⟨bLLLLRL h sub fit,bLLLLRR h sub fit⟩⟩,⟨⟨bLLLRLL h sub fit,bLLLRLR h sub fit⟩,⟨bLLLRRL h sub fit,bLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRLLL h sub fit,bLLRLLR h sub fit⟩,⟨bLLRLRL h sub fit,bLLRLRR h sub fit⟩⟩,⟨⟨bLLRRLL h sub fit,bLLRRLR h sub fit⟩,⟨bLLRRRL h sub fit,bLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRLLLL h sub fit,bLRLLLR h sub fit⟩,⟨bLRLLRL h sub fit,bLRLLRR h sub fit⟩⟩,⟨⟨bLRLRLL h sub fit,bLRLRLR h sub fit⟩,⟨bLRLRRL h sub fit,bLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRLLL h sub fit,bLRRLLR h sub fit⟩,⟨bLRRLRL h sub fit,bLRRLRR h sub fit⟩⟩,⟨⟨bLRRRLL h sub fit,bLRRRLR h sub fit⟩,⟨bLRRRRL h sub fit,bLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRLLLLL h sub fit,bRLLLLR h sub fit⟩,⟨bRLLLRL h sub fit,bRLLLRR h sub fit⟩⟩,⟨⟨bRLLRLL h sub fit,bRLLRLR h sub fit⟩,⟨bRLLRRL h sub fit,bRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRLLL h sub fit,bRLRLLR h sub fit⟩,⟨bRLRLRL h sub fit,bRLRLRR h sub fit⟩⟩,⟨⟨bRLRRLL h sub fit,bRLRRLR h sub fit⟩,⟨bRLRRRL h sub fit,bRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRLLLL h sub fit,bRRLLLR h sub fit⟩,⟨bRRLLRL h sub fit,bRRLLRR h sub fit⟩⟩,⟨⟨bRRLRLL h sub fit,bRRLRLR h sub fit⟩,⟨bRRLRRL h sub fit,bRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRLLL h sub fit,bRRRLLR h sub fit⟩,⟨bRRRLRL h sub fit,bRRRLRR h sub fit⟩⟩,⟨⟨bRRRRLL h sub fit,bRRRRLR h sub fit⟩,⟨bRRRRRL h sub fit,bRRRRRR h sub fit⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [281815159094112616011870430550123876353,43893531317140859200334999466348547,513829190448619188720340998,29856974738307892275596510602104840,36348583872420101510567642270797837,249914984625695158228834904699001540623,337644439144631823594504201035474407442,26611551472501694385986224773140500,186104251986542214890497141950568992789,305741587804228498985678562294759821334,186104251986539797038821883895200616471,204715715923834479875035254791665913882,38944762041267400733681391961640990,2341300876828104719811335405163223560130591,4536095224758256227553485590560,36348583891762914624401709066096675,329669314529127012267222960764056244261,334986226631124635566015799560618381350,36754123136655471211105567013670955,38944762046103104174287087970193454,22717804196366732980586534314741810,281815159094122286975633414628268478518,40891873363221060489675871935041592,233962301564917945434038904101108486202,204715716399240931661029344854877540412,4753999269073820604872522731581,22717804196366732980586532435136575,3169205089899514502266808700992,281811994949073091083036218040371122241,34400878286054996355003299541553220,281811994949082763079942993026049380422,140940972103,145237708872,110339657802,281815159004971260743622292214492958796,337644439194149424428049649083057311823,41216362200273177183272971102195794,337644682622678749505226878858565652566,24989711405599679413259709092335704,147387617369,111951056987,42269670743487100654289191162679391,149531234401,129667010658,28558900526093217473228474466439267,146314006628,139865002085,86177910886,149533528167,136650199145,20122051957483014270628282619662443,212692057483959033993285391561339703404,212692057414605377573633345066795798637,310722272073888647323062384,310729355623630548272943219,129667797110,146311647351,146312695928,281811264772426257750606996552715341946,285803329829589708179498157924395978879,281709381577642519368962177,1484759985806680735895459857299617038740705919328587907,3723878398533872701730916634758,30506011848043778176203174583111816,3268289863133344097525284802697,304677643984648196863725707,1045470398483147446394245491138854889721998,28337441763843861024912,47375869029293145198738,28558900489821458316007685877665940,18956929340295123603777137540251227034217812125,34388352219162156208287,249914984615784383621548223609961156769,249914984615784381850534671952799076515,212692057929625910616795628322530791589,329668097554835392535778668967513034918,233962301564951795799709967101868380328,233962301564954213651349200758264303785,3169281252668872079474821173418,25962752021863400093065534578921645,25962752094399687139706233443356846,265862232723678548598829126245079847088,204715715834702797636837746145349111985,281815159004983351034998308820271501490,34401264525765547754731697400451253,265862476172014914599720371987679809718,186104251986539797038821883895201075383,2308641084901010426155525582032168899842232,25152079700950013291950005302268089,180786690857339584946068513693184037050,144701558971,265863855316446838813731431386630852796,40242836255903469238386607994998974,244597423595527731132124822060070867135,24989711405599679323150328854581440,206045106198743161470135459087714554049,1687966048854480099623108216665793750470852,204715716399240931660975290657521897669,93547390322087401046699689491932422394316163485901,21251964278985277608143,766340220760227519070050025802138394500432847611990228,119644556286174483091781704285918695642,30830530399284353119650688324735195,3208861485626584720714412200156,2376999633872701353405465596126,19472826683277828616282529069633760,12332903453238093325509526112276709,41216362200273177273388948142854376,68698784587136962105883205240184222794426695651571,204328683182217474765066517,217130157136668211506683053632841482839037320675467916736916145013455356793120,16876995224699094920691357011415330,4199373111202938668743448072496,34401432955729768821830085427597652,14280401093490748104616188286964062,394959865772200573126624221910190727440907619646702486326553448876,27499792950249382468102459206299246368366727648334051411418463598744277459,1782706200384914396352170004960,3235504635776338962391850987576965801509503227784738042009461614285302,305886126956365839019381243,14603978715991821846378972008518142,32778473683437399215798461236089343]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3069645932304721907141810388684105100948461987163660157536177218163237466487407731556549768189864379392926305059374251571821318750202139495607644041367506140115313062926295033220402849668594413787010081693578826039530167607073286828095101824467346222177145218284482348848756132194050798673052686422134571747495073012496629319696987376532468250707817466659947933725277574038474320555780218564594967815338511082015636935617211405870801164416845296782817767052393349164906108676447061671713845234480002500301895421036793309550670641007938298689683523075309136270658139833198195808054390539601567385483484447265438399133317573473154487529468766516073832791861425172687844220069553528328532869437331664184038730641032551103869935474547791628275162801176960268379922255944145274689346324405906132964437962775698043262559630531765782011967211790942446798941882536035885251758147451417827356183589671332390427870859945619456974364414380077205563917162949043682400658913277802137800944426578861292460527966716656010168045168242170394489926912068790527373345719063407401510252147842436055408135898548854764956471774543458035118561586606355675995979619159145385244316465759705065891954113722595727424037497567913682432993347218006980141357815344346166948699620639422675117490001757533165347899724450434607346365556188183221253156981734137433873438213420437961861703866080508935116423013609515977582070655714641937691283636876603543905090430673722602915746371973212635576618473630324190521977310594872633449246995576011311128018920944192256615092734239279754031673229739437232415809213097393124465668580383979321697751420957735440171134791675298672744126177717938500856994186914654512102735406088593336054075897617233282021624595155584501559972819133877573781856816574674799939817670401727701345366499755247782416439416005069958425605167884999246858551948297136126457346218844903485146093489264734165137178074629811529627943725634692218181032222061577865976337115695843592933238268036951179976449154514968921540630641874591039996209420449605493686807868476510885083563470922389470099743756192327376617470646703769383440918061084020618330327842876884742505481372362000395302310234519010674523119193064165143118784008027541772624438993042144775197023978704152879990700343769986797543020297907938660846048869504324496874743652471134825259591988649736712980502043031209432293760867548413548258034458115310158164163758604368755795468910376056959320984306968212082574657395574862856611124604719856595306549105672507762613679112042911475024609353575487185289812981760940413959010560760179168074769003348351551387697467908141722488790655699386862166309053766084032092956732175843363901133017430789495989138062651254707863713321147642388806446252174792964081003706746484238124328524878739287670923806574282812531216497890353076250890121546414728766017645281853989091715100075945303320221486220088260699945609336657304488871851792464280575331609427559670757699935843366530321795225860861626265005582920835482505343437584265952138134658950709608977842268721711430170865828671151932788110012329415977782183049718252555408446930080118878467551741129610699276723889569832519657050908739148906613230293029403963280408073092710322538402156643141449572819951860724404763835067996411482301723956640028201695636483585767631067771237221797866)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [32940752769725387932413273917985280,33265310942300775141890164678824449,32778473654422589195156423413699074,32778156741772532137806049237897731,31317961906845500442008207579779588,37808808416700183469757949964554757,18956929340295123603777136949775270468576186886,1782712243390789063004150403592,14766852084827947504147050811986445,3723878398533908730527130325520,186104251986515615127724256599308767761,36750328190870162608664,265862476172014914599720371986606068253,40891873363221060489605483593372190,1377582666014979757872685987214107913327164,16877015066798867961951534610649666,337644439194159098196006006725696950852,1505481382111040180887931163211,70525527823883553201582495478341921245701051880025,124961631004007108581960578077083406944,128285431239459015359662052280944398945,329669314529127012267078777397937967720,1505441481507866366797620023945,90986684556429244249268156847242632583949559370443,22717804197567836786166188569006876,17363000485084535830556362831663958,149553809140667595103219737625603707774,87697815081787855057822541691740101715397028975512,413071664248361300751287110159729606704392688659190290797878678459,319035490681676628510171989515533554620,297767842154862020708585894520412967870,3451286245059603814804090780913873656489562093614666167349924803482574,20203429272158095787779336930694098,3451286245059407649387087337581880958638373546757622529541422566183896,1802583359596551916773294838748,3451286245059407649387086980633842175950015178778170634174471633736678,27720770245254736980859620530229052359835121360264098654752958558421226476,154187203485320702416195154073263911864341802199911188732622277025224055082091918288589823]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4333886099015088639754081848181349844448326902599481295274348093491793780567699183226705211970506956114654246209181866482185870282321775231730086131002419535600494830143257562554964221172350198714744814303703024857092502574211144509327802092969385988084621421263403580000408568683702162678003566713533242817506336338168660031381580842311443316240280346004962650544927801030129072202716895082890194431212010678229894101059874797622523031752651447922204741276592524337739163954963935927408845340147033907278174569816113543219215113961317234287103914224091715515469958205076590817981271718495484966398761615948254255596444835731700425424448385783395889231893087171759584291115800013038300878814019684694813000028186913541598889460210100683000437339879333923064337471734334157252491572311347656644277714217612011935537348640922692263935256385401075684224251930012648944867686510788076014877989552014879081858137487820655768597217868553795384528331344946964068352336001354672160126484159095408951983783289711644258631972318000116182338871996875663772957251057093083062047516845422381735139856182819711112621628463531874846821310774314641326500640340282051324230093455956521299747871723037176071558049393721776411041640887894103119139422450185237779447910383210219160083395997391563008878446287750516996071548895785203351129113389348330183754271556825455719142592943064138670829395271928906548449822589594269886546338555769776335478536176276994763338560084906626212524752424872709805210154044793368410616751901732898726138770291791636952172297206538719980686714257070342191216226509232882417631705002009014861642723766038235758354392186088426314354462997160817440950169181418409236995026842403785634189950051445449424969805197394706324783653564588067715608977857633833973752399714717066063419833234487869306127560935609600075675578008275310514634898369782605085528114130986902980355351595540135183443525278319724849481621239774925409419797046650028417200875656823103265488484607829211651377400903428641316465992635953643551000686302334243540588778355736240837988750542904382893616870197365455187518505993309525017370766015852885293958127342691196792792098248702425146250579536401984909633195499730893651520789200559013966445635813276533053095568383452341469016221117537738476617567512884070263758875152962454451903215844229138432952063794734798275731408741553365302022988027882303302789894814389537673007618391619827851737924580367704488212435447575155903182194116870812267749179440434688624043115365426263440757042271596489687421917325190803325397959816236455852182439454986734332208764093049238606276423584536169695665493747019578602801519394702686571519783391015489877384211686384697187982915078114179769794755366972419407044435697618369891960835616871855790449788356031592085003733075559388135330254014929321456274543994733403699370798074714688630000795992552778367189256587461964782717025154378236782421852039704872106)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [50423787124726033900030455972833218317955650998181686283441247,212690516010896621932307325074059301997,281815159004983350887388327433576125568,114991934178446731835314865152853120144,413071664125755669709049495329449724787508863348444779805711373506,311059148824479106846075963685976282307,5934523216631897545218722287661325828012691576040091915461,138792768710,265862395022569459364472591800288679111,32454242362093741088905258800256202,14605048363887233698891799113864397,3383761304779116035337275443229578189949131547699733501022198879589588,622645742610743394024053130260827859879609455776109789,5517585635291617362219722678271399010874433167775509255392,45200061524308929431303968180399320524675871800106226664707297,4575694797429831507103958144228,170826000966830580864797977427988550888,22717804197572706780649241734026473,1505441482835941850517021496557,3383761304779116059291652832963714853949623721678250706061524201477373,227085899079819989966973051144840082655255777455995671698272860384245552616710,1802583360039219731346795631886,980128205339789712735389905185137081029913,25962752089563983969351706162402588,41216362196644038415075866221909277,88431287059663199561875595973254363853903456998687,114991934178514433009378857693724382498,4912455596463784758257670165796,3464769498153531301883573449277475886374805447944962073855063977203016,127619924696692079060820895704715203917,148459853134,413056799899794437907382256259593281121999666881289777826119128399,50421972644017875721115998077833327515761363635573918632351056,25962682735907564155164629111149906,37321971159045143031472553543996756,4437082994599965164110731023701,14605048363895055118379051963749722,1505441477966001415057699870045,14766852084827504512073304140518751,79660492936459243168279190775188774686678399423868,125626082148349853638616954116767847810,5885348647235191774640653574530736833994301986998142997938,305741587853746100557093773290724791731,2504627776457083889428273678758212391048631,3383883085574954392685897998603654512535257778602139056854560164386303]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 26151888593426080743223326288647214305610710675294944807830586935607714681431727451215123398621708255924595401858390335392930416528029535957741210384584229862451766899306294890088945719383290665466034013779619326840620296130403794061451430650841222890742500366960794069356147735201138015959969902462538895163322717415746882120929747243284295411246557167613635542229555756892453910064803724242989596494461375820327134050766301592629600406074172756231751382466943241141427775210834156425939452320580512052134075539793549128251201018312792856314898210258716505613671560772268265848202988623900135480606845643951221591602760468237618210096525498370557300486756505329953329739922702677353628218351992693287614560719409643788704014151878360212993727661323363482858095454591927466041610342828030334721443703887236490518541922512404491523177015901885058799924368766822367507445982284986694623511051735206588126761897716274877737245647091442001600807798427652701537204978515394386579711152685947053087806201181058639856909581349815490664927507011692180851676406792261752784880252939682764748183093401219995104347983155840515539519702333115233269261965251916037982832716987451079862332908008474623658881356238955631830940097351649340051581709413334514056753253617296992051197924789308459513140313127594655279004920891214340805650873259166221519732456523526439460343969733731186462068657252092355592859019949947763810301072166854399745603569116401734940639430897377084063420018924275231247691998760062047596455469374358543646470323886799931990862979573063080553785275331806027648950491574795723538305701402496997801987864116566764529482213767301118933509443279524690295951024070120328003951692942457745711870132117071947420831079396097042149671616379774351707828294436251987511079285054075575989110170230109729111440599285219219618097361509485609231519710639632493214184707615544450090271630934379243412044591520926540336527945861179453217220610845078185454459078550456027896864019336926938389860008535901499494067892696105162861848830515988358291082543440604539560605165774163395548566761557993515954278623631033230772351977104380025092332713130957981036512304909954279738698269168886703870468368462498001429331135948412751155573674038376275658558707668750652493161504563111797884412747011354740335642536640097154363838281371900531886587129148365636080159677801561641848038975341370897539730281293213510318636431477629086038628389642258921307076154804782250897593820508623840925410830358156338037497036922969046015712050761562766654407120331509820772051269481172497545704581323037790256491956474093037394408091693741943510913489193716592727717015600093820867356285595571344317696607220665584465058742972034159078920273440635109362736060094043188439272577931498034913047635868584210598180023288283955580983363828830128243061930416903453517140631310752680063023391938484599772736876569965471326759906755241784690540745718921032598879209580)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [50423566487273055086903701300778527198008741798006521736566455,140403185594,413071665719557019982540414183742752768710056672113296790106773437,38944762046103104066176506045405119,227088549579542148618544119015951452597051907100753249687734301932489233504230,27941653094890764034495948752458252838443722525259757646289562869614876667,12456881115451321924822189862691726276074700509769329907711]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 724905730448241257566770481498144471777313604253786379333922646710254131252002864667093221616013155476246957413769277936287164252249185795551140814048114328578110328225216618724229115203634782337373089387645128337336451456171599245341097907025881554019598192254189882899403097279078769980751313309779448596605870069820236458693050645960441593435249983562441747190315982612893756368997968299093871666073924217555329981133901386557203679267558910217088738004634832760835000623095028894908394346876480958750447178089282054703787377926675943028544977267883988290586533454134174857496924317401618884502472047997071354053306226317637206874403071756731717712034860241920769585771755195385345622529109318194799275712841234973033162103831522684314566364707648729918251063810944316603188835699739859473362365313074536431172259477898174859002539193960445861410854690501953392718152735969781372941186072383341177097658950478711735674126711154628115192227472056471471434220484929733265015562320416502240972460883323964684453354184472463606114862646794204706027655201427237665426856927668002553624505077057728679201420368063004988885858961840989618576866292724195396453599231955275808343210998553099596427239843705240378555035057516546841409651322222790294475700020990546916876440440790396671564530583771770040653597604192581382071002949559257571068121790985650189986898500001245858986665032802534878312503892684297444745753816688734673064249981598267996462009901562338995815729415689231547554662895534504108384012045653873846019922661528648694392891545753324267915318102614946998492716076453916930882585304010378052129007504654132223800467020610131742545927284560503881687339754638740308043859515136296624763619588303715881584167827300753617402727093738006003274568637650816084015883733723645322475475746077375624337349237883108638335359939596735732995887027942197646520843159620141039146837726566559965622727575805346652144630587681129611664497703730720213074135488203595221505000186036838102977046445725919598003620044751373461696964678096039776146491237888643194071475758277416588886961410372956033562849687017689933397340283288343362960256358070255970584950147154016601886637474189439493488221305304908436486884477440234059325355679596971886446363196117874260351336200162590722765577263885924385504807348272237944878687501852551221976969998057679885708772322488592821514686220229506160402223786827533091600321976482576520091127841612502958596057010359827434454804385733322178078891740896626107859844085209643441549253881738641164319393881618873001150010712771602823597484872501656051553417646578541687325574845989523482137593414656831214721491659541862107312137302223838310405172159379351813629030210232265358588790624055145554286051401926521417307265431364270362635519089802193269309836429)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [149533595654,337644439194159096572332202881644894215,311059879228909325849004238567654430744,50423787319281862790837452903288910250081511733462958424037403,413056799899794437907382256253610618890274847131315124634887755894,3383868262977174555402154249443956765536967554618405943197595194202233,2003742097826665192208968224000214316783739,34887794776707811614253449079101599,3383868263981559884900164611727642652880792882869965763624741401368767,27720648810309013957863434750566678625684671691784781451009950511859341681,25962752089563983807211123655055731,4952060006904763897976056322420,42594189297145527381072347183257975,35374632025900666463176820036082041,2504646385162247045344412018594736892189052,4001278522268382470111868066173,4575714140242945341170752362878,249914984625687903935524994637622909312,4912455596463820795857493039489,45191130075743243011988127459416450,329669314529127012267078770800868202883,44542568424457712653901311507503493,38944613459447729001544549563111816,40242836246231324181125711494945162,212692057454248473050364196373801212300,41945152189828673927506035142105487,221997789259475642238628202140653787536,416363076617914997764791393537212502624982666956253239169484691857,4555904682500627811459051952530,30830976061325863755319076650916245,37321971173552990790660860997409174,2693952182760441666778899552665,40242687689799242288995239051303324,30506011848044368562085525836175773,4199313873395037688543783950752,44542092968426389558421815418263970,305741587804222453912633502745214982564,8921354423558972639495860784577564624485456295,2373977959347879584934389398718513078213037,28559821554692257059485365404211630,233954513109726621992815307437795219887,26611551472501694331934218119289264,4476666848432088471460024293809,1383005856507937219655295756560047774142849795557300660,249905249059177049409469909313231002038,5031294213457524220588436396471,3486193907448872446047302982072,10170294181257344014546427426978271518142339518,33833218411203021913760687714834879,46824574899580458432181784957446960892412802834562319823621493549668342210,265862475865002157194043504385235360196,289791419692923541869961864077247125958,281815158995077412869076046160164297159,30506011848043778158188776342067658,4199373112531194322840518400461,43486615319706200879726026239842766,45272259714157849693683916464560592,44623222606840996240117604423408081,44461201043516497215909047388707282,44785719597174923942692203409283539,45272497427662564032866937440147924,44623698062872319335597100512647637,45110475893359959425771834543512022,45434994447018386152554990564088279,138791328216,138790017497,138791983578,139867363803,139865790940,145236400605,145236924894,145238628831,145238759904,145239284193,43893055861109536104855503377111522,43893293574614250444038524352698851,146310601188,146312370661,140940450278,142011308519,142013143528,142013405673,142014454250,143087671787,143085312492,143087147501,143086885358,143085050351,143086754288,143087016433,143087278578,144159971827,144160365044,147384998389,147386046966,147385915895,147387488760,147383818745,147384343034,147385522683,148457953788,148461099517,148458740222,148459788799]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 22140213899193359816372734208001930759623684544451256261489509930566669221425584937039213110112319360429690577284479095978379015895133875937460188308074867107820713026000854947849862544146237481980416569334679245494481399323929288098607209508506047019598053372799104076368823922363011614892407248324658045733198715928673171647026474311442588161884988589260313636749312198995429289012434573932016172539925246211755759678682566359226932724667940114893138291049473598795323149512920134700916946514061360126037230137847231431771302915562164254742899009547450748568354085346930244536781602518697808483508151037875696147537357128864231404055685406542794708682579618477718301968091723087878624639865986293601649689830772005299188207414047121603719779792050054442709614846872404915273895093781004632860831018761048119260602732802026110603260524239158571473934510637818188113190469823718756737320924974347758395412230698364390307921611191196180205090976945965309366451652716903401431483811300834774946170792465267510977609397675821076264511110276526725859208428091818602430820654037260322984792991978395484022188301622796110768147484133220991436116931283377999207932139168058073177720410155463801214047184849415318655402276926115404440549115089364255141720241119924945361081534442048759980553288508877980736231750140553755010248931342572749697657876514352642572513817084877672382032222195039895831377653032497310574308841671458365610953882371723823277089558517268992891211958109383392495756959939182119805123170851768979582919049451045907174055429613583868697338196731721081077415475841429052356263975227841594795356858399393370591040792923399419969168122520847689321857845044351334254209826932124623804504447140390224504796885123814904420835824344775107860517635516443447741195584194583215669660448270236398830634941693835577156013554097539630705899260992824056599801790553111126288520323723595998625310477075402726527841174235547152831764267698229882017887796311862054090566193163083018122237836735368287222895259741796940727017224141838416589930616360652472364438302127097244614089972853975101617111242636333301169600151559998277248920611352616225414587882843352567608778187779102323484052596711637576120349401648041938034764618296856712900560228073251848037625480288028699052141113066476595499421687633230909620940949998463216142114118351815223213197956220687312127491142026604580675749887677084134865996493182387722697876556112524097167752576017311234220989370748487607058672671206128224268949278382786539750089053835121758348880910894116801468391514103574314946200954065866056142574406581794031936936225117845954323852181030438675796312586083385329797126707293630282515112470567189074321013760376462527645877558343933617378537951320661799751952358790094890291834025152878075507548150173464806563291460684671368295562596789744666571349632022860919654699531668466915281555460491007708768429042508742476472565971023885185951394484122547388157848649866273933033981602412487454064435651056997324543358623864980983257043542619318979180048319680510527258714691933680017670164639630167853853451768514480038044570711277821828811274678883352337794107790310199611883199931722431656037108731322183756165313391280343578294868247216)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [148459919873,44866611522084816285204971438840322,44867086978116139380684467528079875,149531695620,149534317061,149533399558,150607010311,150605437448,150606223881,150605961738,45515648629401669738771283479992844,45515886342906384077954304455580173,44542112777886345611356556604086798,159523262527675440884594720916302338575,130279922101853633253984182421229279760,43893095480028267547037878207060497,44461379309302662587322272380754450,45110416416619516040888584421906964,44867027501375695995801217406474774,45516064608692549449367529447627287,156864157677295512735930502871948925464,159526507950930367488157768059916392985,156864482255270293048355539223127792154,162185288936490540856786329507153975836,37192095212952838642205,34401264526974030852492955592595998,25963197756440607443559670334102047,4001278525810229396459773073952,4021087984585618644093417134625,26286993318058866233089087030532642,4001239836642154801978277468707,37159692081219635016118158491752996,309729758638744421959111174731772566053,5031294213900534324130001361446,244591987909753952484379093821029784103,3169281252668908119266956417576,3169281252668872081673844431401,4437086614293784211702045219370,4437010451524426632295009491499,3486193907448908483642562452012,3723878398533908730527935633965,3723878398533872701730916669998,3723878398533908756916214700591,5070913132336810622118589897264,5070913132336882697304813869617,5070913132336882697309108836914,3723869935610413541557664487988,3763492480381300689683561191989,3723878398533908756920510716470,3486193907448908483642564024888,3486193907448908474844321946169,3644650234838872628229737814586,2674044787859293618926168250940,3327698894432680633322242054717,4753961791930654664802058639934,4753999269073784576075503770175,3327718239459457803828834081344,4516285764802221305012859181633,4516285765982939033117443496514,4516285765982939033116906625603,4912455596463784758257938602564,4991683760158784831759117457989,4991683760158820860556136421958,4952064842608042356492755147335,4357848780225334956892925729352,3723878398533908756920509667913,3248480404358026903089242708554,3446574989898129970780940671564,4714380351965818014969986161229,5031297842006212819711761979982,4991675297235325671585865275983,4516285765982812925730270485074,4516285765982939033117445462611,4575694797429831507103957064276,4575714142308998702820923480661,4516266421989107470946063882838,3565402728330794740662689602135,3288099321908733349558586055256,4555904681762703998716461062747,4555904683533645479585176230492,3565412400770423369019350587997,4753999269073820613670764812894,4753999269073820613670763240031,4575714142308998702819847903840,4575714142308980677426222144097,4753999269073820613668615756386,4199315081582879438439014734435,4199373110022220940639400630884,4199373111202938668743985863269,4912455596463820795851050588774,4912437462133768681051288771175,4120096588261364548656664418920,4120135278462438790265752263273,4833217762395335503453115128426,4734189810298395324043813132909,3565412400770423373417397099118,4120135278462438794663798774383,4437086614293820249297305213553,4437086614293820249295157205618,3169281252668908119269104425587,4555904683533591429792578017908,4555904683533645479586786843253,3248480404357900795702069697143,3486192702064917763363886340729,34400878289681773813847194585012859,3486193907448908468247252179580,29856964820280173081383961145907837,281816538684205374286563181400411249278,40242687689799242252902669551704703,34400789156790314666822143133883010,305742966938750860027394045238614334083,305740695368295163999969028906449017476,25962722379003041012127721604520581,4555904684271605314527447882374,40242836246231324739633639013784199,4199373111055364716153771661960,37321971167507623768632019378084489,27098557111761118949484066494683786,41216391921713714539212265485671051,34401264525766285732600836907080332,4753981135186490356633856154253,28558900489821458225922484426283663,28558900523671823896985485186177681,30506001937269170889557269914819218,30506011840789484866328297576569492,10170375857001016433112958637201111468789570197,181245115454917082018488752111769658049384592710294,168823957093254055133703095283208956804547094125207,30506011848043777960030392737831578,30506011848044368562144912617511580,244588255807735177291915140219210865322,38944454997077481061004461380475563,1484759992229295328477018051158059450253077572833778349,2341300877963929563555027906908830953806510,3486306342124979222029353884337,30506011845625926320801142173080242,5715906952547434468877138165750547525143713307241195075522993219803832,372202987712335879953086845153663130299,36347989610424589072672802137447104,343615741612568160409747186292697930434,359572481838628352907392330193072396997,108679582387246384565439311781967595399858722047480149096110793,364226159017851684748678645383053286091,265862395022569459069324686621476657869,265862395022569459364706811967606889166,30506011840787713996911619969030863,281815159004983350887388327426060098256,37321812696675042520708286523022036,36997244631460116396829827500612309,4516285767311230720409044392663,37321812696675042628810070742702809,11770942771933746296432997688884831961569813430539111537374,8921354423558972639501905561303633555563846367,38944762012251852933385782236814049,2308634438761130556122412227288299329329892,212690516020836410021178806148493482728,36348613544293942248382821322201834,38944762012252443301271329315494635,19983776343617473274592404213491803012799568623,26611719851690145441419647567272688,36348613544294680244246560344677105,19983809010724697684683687476414479662195317492,30506011848043777960030392469330678,36348613544294975356125141701794552,40242836246231324721562065900444411,28558900526089675608276736693771005,364889393821759551409513062005471812350,364228999129663235844817212244012669696,36348613544293942338457013966609154,372864761796469046646935904367153879812,3288235946907562943266064571141,25962752094399687139712835882326791,25962752021863695313050305719442188,212686865177187307444816908431369083662,1287211731689061386546065902521368541196404962178276111,372864193641412136543087978864293026577,4516285765982921018718397143827,32453885830526723783090145503746837,41216391921715633288841700593539863,37322139533397595678552304642300698,34401432944849288871359028661459740,37159860451945310204367207345003294,367547281658272473051472750623171648288,366885183194205914126007423695959202594,10259508055075054223774977960131115539600349988,38944732330706457938591391767599910,36997581374121130480728698708564775,372204042546194121397460360335843203881,32453905642403350847595833979312938,372203474559489802933572223882201471788,28558900526093807769038834514271023,265862476172013705378482625205320031024,37322139518890485843187749662104370,285800814810803691075644055784470813491,697740538412041342737865508043368125121372188856537338421071944502,34401264547527393225536329593559863,760351718247268165943884143597198641797395445489179450,36997412994932236667391094057835324,36997412994933269703086823031708477,5031294214637899650934769097535,40891873368057206490011954241608512,9991920877468806445495314853865972891526994753,4575714142308980684023291910979,3486308759976618446887509302084,4991683760158820886940388956998,37321971167507623768772758745553735,32778473660467661069167947305032520,2918332036073958453217871385927123748330314,13462805794583781433799638693745989149105014194061873617739,3248592836820578435619356941132,36348613616830967308897256181635918,36348613616830967416983647238527824,30506011845625926573037906215738194,38944762046103104048166506657520468,36348613544294680244259755021212501,5467043063247482092334092000087,37484250253796350409202527539338072,4555925234239507208155616025434,4516285765835455165716335205212,41216391921713714629284258033081181,41216391921714895220887385137388383,212690516020836418285482280756957944672,36348613544294532688325962169228130,2439425823195878592472441344927449115695974,40242836246231619437187652528806760,4199393671353677495840956226410,337644682622688423272516633379289799531,91720022577360308410196505783194714684869587344238,4912455596463820727671933410160,40242836246230734317731287641004914,38944762012251852897356984680979315,40242836246231324307301269463538548,40242806545342526317200218160274295,40242836260739172444787531461335928,3723877189607836898926196956025,3724019842854803642141376256890,38944762012252443247225932884712315,3248480404358008888690196355965,88431287059663199562113333663126607758584455469950,652583508372738039732870895018889753183289364921817984,156864157617870762744337563727712852865,19148842992262549350840910433328003,138253991962742876746046859520825105285,85507971509219776392542182685097958881253405596550,2337505251030925999026462628745,3486192698523052831418128276363,28558890586300848794961913619979148,289791500574969112473386972039515609997,364226158998034972713555643951269649295,180791640716103037802978328794078911377,615378959296248039395662740,252563623901301425182015823323668028309,249905249059174629048298761330619095961,337644682622696886934710375181049502618,25962128096455789640779783964760988,285803329829580036330057194135986019230,36347989618887069809970807240137632,40242836260739172444772137492323233,110286520431518894177185045504494482933579164513816785898281893,289786957275600186021736869247859727271,36348583901434321181318742463749033,30506001942105612253966901412797354,13462710013611808217151497037671869543427146709141792857004,204715715923878005484186006542571314093,265862394982954168886535065768265522094,1484768762309598666152902322398042778309344981476088758,36997502145959059028320866741263287,40242687689799242252957645939317689,30506011840789780536655439535545274,30506011845625926573000522282572731,22717804196362452921557696723033022,30506011845625926572996116450417600,34401264537855839094671104567024578,29856945013238510993142506262535107,30506011845625926320801133582130117,4199335634355046747838459714503,22717804237470210811408946257206217,22717804197571378741176723944250314,36348613544293647100473243922865100,34400789148327833857451142240508877,3723877189608053087101741964239,32859425036723027394228198677519312,77468240349793795035906864519609954055926531595217,22717804197572706726601647890635730,3723869935610413561348873788372,618771587533596297235370427644951485571617507766101280755446029274,1287211730306186514487164314473547623599994741242371036,186104252313358385261837534522327178206,37322139546697403061859105378802656,50825570876210326875584886906397772885015163225004994116295649,11240925983341441521007394059237973753093757923,265862475865004573717246933364547754980,34401432907372293315395946845314023,30506011845625926320798934558874600,3723878398533908730527935536106,29856974723800487364426160070466539,30506011848043778176200975827377132,22068856289649154070303106226592752,25962752089563983933305310782462961,186104251956814728986137381747525164018,22717804197571231167219736221326325,37321961263987309521768161523145719,26611551472501694331934220267068408,30506011848044368562078928765492218,289786957275600183955413381805773593596,34401264547527393225527532158753789,41216391921714895004714603023604734,186104251986504733614702056624944880639]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 126516452739072024954361764960322181086058539187409434631106251891902222231884632712924237301658574434958697930700705023298542597559491157239046400024644388760784318048883288740455193357469078066152247248308357296273709119018870542387272128809868569486875550205287837212804411622673281588099479120759235795061260062506612081872661078392113270850679448025682965301834279582967479229865402522197236808506281058033334363542689142446283051754879257919127079632800097501646840610845841968804378966584242381387407494679536285261592818089209868798419711759642714743771690629953806815291370613021513907973702461185545468038172483072733112886181709352016794373706268223639175356141800634100643894628905632921447164578333746066794943533956999729849567994789960492931337629967128761976037979587392245323771449911844747164022584588734041873889732040351507768787367047847344947472092512830706426368976884927419686025774319262728705849573413359620659560490362899577522797433647350028713042976915930719676985238830037387951175033729603228551131662023758150269769027290496664153182083036093552127313670338785677636652714195477603933860756486696667978079491804645503542824403555486388601179800718512095472698320951922319898479137721469240655792260380338982511921859109614187806276672416111734801243302115970018823818077670029329212320292125759520267153773260257709640522030186605038403680364008692003938824569793508867125700055061286077446425422911708831747704462467973742524793020799982227896068292603528953405486792053479919347584652996481121045766344081731131492420309684472037360028780339020769046199278302242298779826118004962008126135048417788660942174211390804919183181102218319742412575769279927436614297682475172709328589441239651914367124398372132933811427608931463774957700411204631214794477877545219982117538120515671686632067566737632325818006118311909253171611977337178768507737338583198028519135271427663341641229257795132074020431675672521356220080162075704294417153196608670281909903296618394839922645596865942089145621713912782252032365315577651189597227300537607506097627968128975133982176330988889269833711202000451778956753746571355454375674689922526586781951210062536226589398279020038490050864365267516547896337714183639108205751196762532292608700980433695200121239365090045949297960394308475661952805407033730997089044975905661340822261234785996514054040159070094892875958925058356112192135189487126903974373239864339044628629986033987325805685628524196574298185736928167350530597371536175265114728614383200495582117554131723556725557751448360206856503033821233662439384319054273120794919421543923638138894098199915356193571591239250049782238857358063608030133620467150194000081740691113476893502684156075303983132714982160733677844870178484722700407720946801952239101191789850391903474233133716666722907277508512813205883332303778847706340254709825269319555089119908196454089744431436582864662049748941614313979287038133002652106099440405691639946892591572052924056137292998355979566649085975930653717088461318814203924168059618729571206407792192651486196062450387958744925003654220979967118921061410449686987214278966671769937976809967573115290236593490324665314695281263517104387112335327530432994642288003852509742553524616943576499853061003012466916929719195646734473355632036177001633930946638535813687637207700994098930542795732591727853369487834980794569209932364724201401893933295651900722139317226871668828098245959224849807157373241766379944939977762898599749350635998689997298232752532089599933655208445596097068530627191431767456072421168603649653842521881512172566024086098806324038565052719602712813600620372108031215186614109504704877874794557977158934038139349304830014318411725699659719752296577462784238818777858030289835073416277207105273505184873352217648594660296473967520030195169779659802350402539226814063961237487857880186658584513931261495593753301429761999995003825871216283595279856925910699565994291284838625445108320952090678991281144016916292868813906084574330762247019119561970812189033142589651668484337275355762472995572234265875370135777471773588630623540333374637983688296129115095845126246225634507573637016366709891291945250357867157048967113240673790980234170797624737865132541338)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1524566032273753859441949344028638220688387,22717804197571378561028340803214342,4437086614293820233901189405705,180789044280397931634582743388680100875,22717804256813466701143979221195791,25962752079892577412450068075027472,25962752096817538760938691644267538,36348583891762914624417102766185494,36997412994933269685059215350307870,3723877190198438993646545804319,364226159017851685929270266100464589857,212690516010925636152086164764332399650,20852535692034681337991861233949740,30830520495764333570149508827225134,281815159004973679185611375051235826735,30505942510100884899502292956060722,212690515951494842859830994535776787507,6204293319849893417429793817512894948761965077322581777462,10691527065739337668168565762784531091430911583821645487161,34400878286055291574972672421108796,227315350279731086245170045999448267840,413071665327238161520872866444005913818188593114131353329096301633,610537204314592907639757893,28558900489821015504066916299676743,170161630516349590461506159492251130955,2693930422095688636439908981839,63606787785857039965270,25962752021862366931282220647488602,4437082995780556760637812776028,22717804196366732980586534314548317,186104252313359598467265745455904562272,36347989616469661018706706166717537,30506011848043777960030392468413538,28558900526089675608296528709917795,22068687851210498055109441380162662,3723877190198438969444136557671,30506011845625926320768148233297000,30506011840789485172573072236780650,22124778662765006216658684368959953019809995886,40891873363218994166107038874836079,38944762012252443193167342312889456,34401264547528721481181629229079665,4912455596463820795849171541114,107672401642208914668847549764440535324932992090149148984908931,3486306342124979222029355457670,28558890615315806281448172446293127,28558900526089675536219128696708232,3724019843740301400874963180681,10691898216637765716295054302722819947180240074889847479436,3486192702655213573723934170255,28558900526093217473210867515956368,34400957517844730800042557158235281,3724019843887875353464639593621,29856974723800044570442618959862934,4912455596463658604682418625689,212690516020814649356425727430185983131,285803329681024812730722144474942053532,34401353716686922271041619294887071,40242806535669791468595893700566179,30506011848043777960028201499237541,265865153450081387399248813215248293032,265862475835275876673440246468148993194,11062503686205093260427672151650747025093369003,22717804256813319127191388202572972,4912451970867007552095396338863,3723874771756197643273661881522,29208918073457376189238369511021748,212690516010915964745421159140854602933,30506001937267399713869420776037558,5934511243279688930608498002691206814091846508622924848311,22717804256813466863251574231768253,34401264547527393171484336630308030,34401264547527393315608322141363391,25962762000337853134059480454012096,3486193907448872446047034547394,30506011848043777960030401059364035,366884615009415469799334813713528626373,2814900154965600207172963535608499517070537,1005799587227802531683960924766967008064160680210865358,2814896166956965548166833973446692259830991,36348613616830967290882857672154322,366884615009421516494486259503613975764,186104251956814728838563429156238138586,37321971152999628327417926403071198,303082807254484881893733984622384094431,4536115777825355249546074103008,37159692092101738334143883918810338,37808808427581106196180563319692515,19148456740462739592814643741039844,21905774902143333542426947486850277,36672854840491326993900825301064934,4199373111055454801342875606250,29856964820280173009266984083823851,4437086614293694133112160034028,25963197755239945819331059543710957,4437010451524300507314308259054,4437086614293658086721343986927,3169280050826692261144004304112,4437082994599965161911707770097,22717804197571378741176724213046514,22717804158882210558498054978411763,3723877189608053087104158899444,32453915507237153225034192329907446,36348613544293942230364024766209272,5358043881839388128300522249465,5437269626206829298261298420986,4991680133381109799695511461115,10437984803371554735417746909729934941390216444,34401264537855839076652308011031805,2693952182761000181303219723519,3723877189607998975727633210625,3723877189607836898917606006018,3723877190198438934259764468995,3723877190198438927662693784836,244587769029904690242607232778732215558,34401432944849288853340232105467143,3723869935315211555790528486664,28558900526089675536219141582101769,2439425823195492343089745482477069460217098,19798008903380192975681924988673291,19473054507772880967357754018110732,15903310803448929840574241018223885,10259578839124853719101545651851771107510689038,30506011848043777959997407119580431,265862475855098635551324661907005349136,265862476172011286936547585587996531985,22124647882680307863585052748018757086106524946,79661072799406498990828966677110565560937590922515,19983776343622017019636671540078572498660531476,181245116238927652401969836634248923741556356685079,13266550584380662178397688712712924400904820987909940813080,157130338340949876287351654427621723573700173143321,760351718247338957970025179200175754913277249067785498,1643327064997196478836894500729042973174178612033199387,154937015416500935859068806712253161830527730720029,157130338340921962499440171194290743612240146373918,13756302622016330773350780332153775620204559397657137126687,64492231501395098443045,62721344070318981487910,26773830569670458164952863059582247,4199335635830786269336103492905,110286520431518895649034228607515610245922055599810004455628074,85173405567876140470930848149825240306337795704471126102613292,2047372673828326108799360798565742073093421,9220415168011133331587469989701440507932831157559008795950,4753999269073820613670762749232,305741587804222443877532664640368647473,37159692092102476203906832300875058,212690516010896621932307325074059074867,1487682986315739757719969397078522677585786827585461560,36348613582981044467807019990555962,30506011840789337598651277476896067,108679582387248942639363106292808206479808244286160801813339463,22433420661209552231754,37340191655671083146571,40242836246231324613532849448197455,35569376273392911097168,101210692947,36997581365657911747542756737949013,30506011848043777960028198278012246,3179184781248341409571515669848,311059879219010641680865647646359559513,337644682622694464507413823329137171805,25962682755250377395092883033857374,30846685390612606852447,94768242016,31436873228929464900961,359572319579343058409386526011871042915,265862475865004571503547563730488794468,25532906195880575081829,82955771238,31436801030597938617703,319035490642062546810317863971134741864,319035490681676629395759824617163300201,30846685513757909163370,33207904797183890267499,33208120996354283117932,33208120860014841273709,37340263730857307118958,33208120983160143584623,33207904660844448423280,35569592367010187681137,37340479798086304636274,35569087902279271030131,35569088025424573341044,33207904783989750734197,305740289611158321551894995627609267575,37321971167507623606509014558023032,32322425044052719803769,32617500878443895168378,34683608285487542410619,25532834120694351109500,25533122368662688865661,37321971167506738162793476499545470,37321971167507623714595405614914943,34979260527854463065472,29665913599521821662593,33798056470364287507842,40242687689799241676373721484991875,337644439194159096572025925095593188740,2177940749988112413645503076523699211869573,265865153113343558693827989165887200646,2504646385162247040504576525152799785852295,319035490681676628510045789747369581960,305740695368295161638497343781896560009,37321971173552990664417101361028490,37321971159045142977293001391971724,168823957093254055133703095275830024983467421965709,265862394725460220944642957305797254542,1436882662589568637706964822320335444765721230605655439,305740289611151066963959639724826140048,37322139518889452248935698279275921,305742967057593102470120502571918007698,319035490681676628362580013708703538579,38944732330706457668276424519818644,305742966938750859436593759129984146837,337644682622688421649203181259380596118,303084186616800300898057299273850658199,265861907927817856972708107699985325464,41216362206313673724240839773363609,36997412993724048717539388296895898,366885183194182940403309992635133435291,265862394725460220944642825349101002140,40242836246231618824566134962494877,329669314529122175530332284175172345246,329669314529129426428918825336045149599,329668097554835391945482858590282292640,19148843016443869053687161038675361,303083537579696611559932339797715688866,1481023850501630978185743650274614725320099,305742966998171982207735727863200587172,45434895405768104620070319380077989,2504641069548526305335371426180904616828326,305741506674584039601748245860300987815,37321971167507476032556424881610152,329669314529122172874001137560996912553,2548202530643225197354451471632005702720938,37484250253795169637294854692773291,40242836246227044068126224663813548,305741993452420570985492789197263183277,305741587804222453322986210718084865454,303084186616814806974820963500683795887,2177944737672099768393121896163227806047664,2482865657495024521249288380165442782207409,233954513109760473243821999560589942194,175756099038706969950359742076466681280298733903283,41216362200270815513598770016787892,319034273459790959834652666715211144629,36997412994931203487450418257698230,319035490681695972651595413098894826935,30506011840787713942824443169250745,337644682622688423272246417401647570363,908408510449643334136139104302980209035766980789348142884040842684,28558900523675365833977211120033216,36348613582981044305644446177336769,34401264526974473574346326309707203,30506001937268728167679700815879620,180786691213895330036846605238414876102,4437010450491282843585693621703,4516285767311230720409042427336,30506011848043778176238361639624138,329668097495384043224927410525336870347,40242806535669791468595893162778060,1643327064997196478837300178636513390580005619718790607,1679315081002562307824812103582990405010644909242818000,3169272794910591327533938548178,30506011840789780320482649636117971,941986672533550384683859233555935297904085,33752148201164298551842643976756695,1436883384420160010455079290629703268439586982251306457,329668097554835392978500526735466339802,36997412991305459208547197675347419,359572319579349105842389698361596419548,40242687687381390649757184340434398,329669314529122171988503317254758833631,4912451969686127687807693790689,303082807244581361578370069700687797732,30506011848043777960028193713593829,36997413005813306805456352475454950,40242806535669791468611287131790823,32454083870705731396463146419363305,41945825643711251258917244348603882,25962722369331634455210688206872043,10142324025361441522929803233074670,102284041711,24130533453612936712989247256426558651233836528,329669314529122173021575090150673325553,28558890586299815633187393902517747,2177940749988112413645503184742046965014005,329669314529127012267078777379412876790,212690516010915964745403122748622675447,265863855375867962913309200400767262200,40891873363220765341770689898257913,25962742118342052648240021454495227,41216362206315444395499133776535037,36348613582981044431769426878963198,22717804271320428962566938030251519]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12976838862148046465368744919024582545823668927654735956052737790236373072893414525299218447553806057785592865020649591709366988483690710873874860764507646089240944732575186943671469530981607920352967880147287011936419464903907643960370309433151594543942605195963967486592955178512230529619001962641352741363350434519569513242189922230040901493149927403351800655892744292058872340961929213346521896532986836605022057188700154283127447181300096204778837435088242982140758623329486035163551408703282160232388146587341923432186363237317178367325957282293206444485313132136476093061398259917124479799499500387931894879575102926753232352632030373722464796554892691524784098813827115073483219353668623451875058164218407308220188829280862796197881123010232062282260073995678729616553784503062579878272812635922158725243713208250743756107309343992075226986377214234910945667374351238016920800598999061196743101516717035889346841480427919755529631569955624131247774024869421839497220732460815015011751423862682278384902157393325942241961192882846197828457356113797301765355253707478771701841460619630199860725714900009368792032288430423743521764252305374454726393211072149217318154039245184668895056232764557143971521470675594243906071614349407345155703777064683940426657320473049920105307475451901284799246934226602128916033544409886658818881636181789058881840741988587143287043048470740806579411685104621552154970684183749252394186199804903774859860819465369915037852407121865961935730254824056399757822481664190752530619482203079793501996593196098699678961050637886624593165056109436397711867582968267060438264740496462295720066616030906700986715236072116231670978358795071040521058852145414568418872850039062555285064749848967540082461087556089104738493862701940310088038926277231706596612254829153824651690291266303269333171500380002086190648341223876758986234967188620965411047370466223119420799015153850797021135076919700656978332452063204635300896637859004396985416916428965563027590596054639756205232134952456938543735873950113298369909508718452040635486051678932640628884651152466106292306068461799110600638804030455864747785623110453925062965136243729016662610365685823593495635333057643604275709028394540518444099514077686420143845832164988478647816157808832498058074000033243918389707852254726465408171721286271967653813235572949511225879226562125784846420836938843945020400591527607545327904237133405747693882468473485386255051065189283361241968911262309772257621528701805258696884796019869187093851163830753312068441271947280219015358039106889007023185477471991316693642963737941323914349745526369926493671422995200357208834079386824598472479443256601565143140369880577056968727682526576352134178851690924323196629759472091455447379613873382170047555770953669526207123988753798168159265396329378527992942377308018375177091033772840601718720969772252125361657324274650069295559396597091839042577454773260315807101425728861399836054996129247784465918845805514672456285386171323147658640324220656839344557527199610728564371732961037996799192459318699254806985748948838976512661980891223780377885019659152439765805337390383962123465201326562954453582042071849334757875960407150303745223371710619085640191366437111236814895219144044320350888729964802797482102667234870549746750312089363418781527035495111925423825062606508679927885050999519667410892997665506766801684369441316768759181217781205098714428520702322879680568276845904394739322815463784474212976576229512795283204610228639754931699820638757794480498961349622826204800133461816362222660470986941406712874818732767446673127717344734186848669595501643579150358643142902847154153787959549133975743821336468531011695076717618376343465243407317401640452233792282820558630528473718061028375332762962175023948098464235429251500179023726928851954218340278914056651364928704442979184015553408493975186781636642055391628162518042158027601215402414020398656055186121600573474325461669096207237388053700834607900632687143001620230547660507539925302999970301967315225695553232602503127255196635149874580122698922951706973033751088246077541384644413433950315989079047448878152908291515595895971899094544290214181667862111270207692890354271272244333184018537504693955327510689862275271503720477573197091258314153683336952253384064)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28558870808275177769400370908372483,757360023860510168089579859809052980194415648904420868,22168203984436225330360084765732438194275327497,35569520300643413925386,73348596419527750458891,156867321842132405853503949265734344205,291385510537071221578341902,8029210258143395572575752797456063657709018642,17850580627670784019371763130015251,2337496788550026446072191753749,2337496787664582730534133276182,2337496788550134532463248645655,168164624139949414139414454985749536280,18256337764510870621719917417307673,2337502833917084354158994759194,2337488326069397230059025702427,20607184515562203670063239972426806653237173789,175400535984487510605502791084166538251583221243422,17850580620416196084015860346887711,2505848170378668872755913006624,20528027062451702244878707438755361,20527908220208668718135265504894498,20527967641331439860103998721334819,19067644053388833872621995821735461,2337496788402452493482515340838,19554421889920217617165332783930919,19148773691802555110586853605613096,319035490404370806155329124538576903725,38944762012252443229207136328719919,4922313169478949761892550811185,19148773691795766096273781121719859,1225153446653109083088467193679293788560951,1023690334131977337424957654909690617372219,1776421209382041798447043755141825720462346345754848291152797122100346117231210256023551581763,13658306728175888440451684103284810846951407529731690176068,41216362177296502214026830560206405,1520660311892185421788682554043998296819376446612545094,102049786022059234541301374964499984035352362580018957380066887,18256278336133659118347871094152777,120541453898,136925088326930760595301629074065333836,17850580627667980114272559278169681,146231956214627402597357637595424202323,337644682622659405658518898293504319060,24487535954191061404309993504554132376763604566,5546274849882225553863759470167,19473212919364259627055729905278553,1393942807270115928941530403698914733170267,29938936276056856999527197572898398,159524560245330698737975467878552215136,1505488639208435419909559262821,141579658566155506728154078925544955495,11196291815866810011953496488812623233258987112,30506011845625926320794541882056299,40891873368057206688117553503116909,30506011848043777960028201499139695,24989711411647997950219589423767154,232516745824882298066689752075368220799598740882535889214082560475758443732598,24799746386970490128291493560947738359871676023,5934511243279689001405841217820642045796183792581303967352,307070978079099702404504934646517702265,30506011845625926320794537049235068,30506011840787713978833449515785853,1306833842785742463093503094183702638993024,1306825203371687242029502938034322971074182,1306825203371667401134376630210027724512908,30506011845625926320794536512364173,30506011848044368562083334866083470,1364963618125977752894378819125243626642436607531654800,1436881192167671346992747329034857923939188133908291220,37484250236870208234870812166037144,1436883393340556099829795135647712727098348885076713113,30506011845625926320794537317670554,24978228573137909871859982460410722200188460701,38944762012252443229196140943810206,22717804256818337164043176685182629,2618967302579933246925636511798894069915302,25742082308306236189992682471636180763936399341324559649459461105719884222536148950705,281815159004983350592168292084633476786,281815159173344406336611280158658567859,93546453560112658414020752724406134436395706064573,150885228102207156482906656400770440907,11240729950785434305493298698848538184578014927,204985953417470412298690804401400174058477997104855,12332903467744760529116894865759962,93547345628035547641811796743501810342506040762077,1393964076459769102956566077935074203508447,170160007765086287672575442036093198049,159524723336574566287133852779850342145,8378019454101374057861380729322601095990248554709931307552405681559006696452967222356572591202073,51427706719263867153716922864432919234274342532317228342812456,3723877190198438932060203425580,1364963618215115389502895104754598273728434377660669746,1643327065666295073331153885651754327065492336977485621,34401264578959464535507890432220987,2297891170954439507351533887292,337644682622694465540305390667305688893,115932833384352758121808822752421377923043233007202638498618038688574171025430879970649334077966622541,1350381346337567365352815031900777377701714,1154370727055254329263185896672870827335512,18256278336133068678422324312645466,1679244930395917617550144853392937194804968439681752926,46824574944014304617048319081681698264878885295019959809397031021622959970,1393934830847366773858646100395923018981222,1393961418003945892970163009980745885785960,282481720757956802662868950435412680555,22717804237470505995342922628996972,227991739753979235498165667515899092595048745118509945759641992372652704636786,30598932415422717992749292110842458334928297116112365390574630940215545971406023532413,372868818367550475948024507133602668414,1393961418003945913521901943429441855790976,337644682622694466278175153615687753601,108680367051915592263503531128601945531216954590673278299905930,1487686276389514534842249716874403010519696007903158158,8029095918612566411823950622484069674016579472,319035490404370806155455227527166533521,1393962080670386801436028465437770632503187,329669314529122171988557422022938435476,11017804181856420886945881501188947169975574422,51427927413588259894050189672229028897581144516547249793769391,1524624528528546608330821050377145428484016,1897347488296107262439148522248502427283350833787463273415220400856500448843636663,11419359170176684787250202821034537360231604152,175391615838862574185930956338293479766306453036986,30507170561130360645540441188245435,8118168230980306550244714316082965163620900798,13266646371565043334989264459072192851646088193401967714239,38944762012251705233330202360160192,4209259706850570723550655258562,1524566032273753859441801733985678874156995,459605074305617124951858363367999867070968674460140027451715465724028143640523,38944762012251409959220845788897228,1393956765705960650600754801656270355537872,3723877190198438969452727541713,34400957528726243840259128787345363,138907110378221727830316785277156753578265706428711682768392590847723412476299871560936789218798706658,111694650957116006356741573428511924901310845115220704864346085,202063083947292425474191993834082590116234738114536,5885456407404666046749715205804387578604832071425083416555,789893615441571526540242964508696466457332862835293775785630474230,38944762012252443265240331392655351,30506001942105612037758934926008312,149555432198946084808349319839424815098,11196324492943731198000506512623504509423919099,142244109452965616149556444025493102589,249912227049951259807117479730839494655]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 15733652927633036562564693954401357347966593547385254249954896147302826743945247361980884874328739408370489392802469963326481052287682552736878665091569960976206764852188823230673237931620802361128916876106303782288929232691973432871892100644066679608962922191271947676703545462256621792127932017316254961107465632850603503339454213811915135216820436956262967390113522605371518089964095124235182306507535169636666692452992513265339841746556374439125581824221843260840490783606519411536774418948544579287956442059617206503598010783159042086803996289045701819680546389678067593074800901093012452548864113043645078456287645339498805651518302659069863009588741483406780613511592587542813067949099789338124943026336404754615517846358378458574875116324427962300558984836342321542170878828980780715929909579163272840381056819970904559955659005471615020301856731319033197201071527705454284432741342893046309858916403830047259928009683010180297844511983637181098558594458581812476912532881043066470518203213895179578480520480421646005395935455249723054880691795628471405211866354115657433928528573001652801322872775869475373971736863798346019167494900347542312231750457395904702257675742944262132615474031215173789804622602111659684556402802441839796485033064930669170410935754621062040575913335539716406000745953885186023507819620076866484998253744753553876117516026272928640410130857889305724183456248402177508647310671422913274351640472816590061372610112292525039891945938778211679901077447794607937801857706925612980290435599187878020507794203079134224892926746505380641787953444117730419762854828610094194289142455336681567626347251388799472734809055505717918246541727539739006159469809866558225093411477492823670182989850261048796263205610830732056650965423439451691001887649579679260952895190102978387513551635943191795825490511774327310408531170619265776666615538822459263278538385824024432875729658525929746786322919522280649290606882323403447276135291079536378971354474764873775051886997051727155457213934723495520282315410780399307081292274333165376774864129428311223319601044313396907930412764010744988564450331957110302503016194621256699541812948865912518952812560689289753488767178054734217754784349791858812952171929475534831868219170581070582624083101497893935215775121324296609572719113128041152764254686722830497485048434079797435027364920344854433616430128938577088814122203808815210120831402848807469959524756304526157205189994957540039482763768616491770976279585173845474723646322816824072236058269839469784189308608565505413904140136131511139324198386908906958727696920776744301291451484012750034657074649184520109849566996726856823712582813251035942887711886435443843121005071005201920570838200140453862366311612387229445027250760567092383337623800694249943752933975777934003324228811838309580070360859035135931797926060369208329876648198133190860715866292487215332546096822726545547856805286945257362421641664700185120531398838292976522626935577953261480980368164811023808848843295878215943117684657081908370291690214275223239944226806191835467921400998194869848975231906827492941605133831283319882389963103679203454526730509863280281934659141300084106181885152547477385380125153457570179268958715259689512497713569642938335677475330760417576383942661257437521505549365362559035256838511466757821768933649830812290274380579883447741457365772774433814819873840189833242506)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [17363842387075701201752398134714368,319035490681695972651577398700385345539,38944454997077333360948881503821828,1436881191097197457862408640320889276559123451069702152,2515514818518819519713472800328474950213641,249065284440156881873936397,16308968922016738675794120237129742,22717804196366732980586530824822800,34400957528726096410430524084166673,40891873363218994148061854039777298,281812644075331435791886398849826594835,2439425818733362230287263432924218678550549,329669314529122175530638528949833539606,11196210132145984390240541375394141753431400471,1393950783611646293367418692644816489652249,5476950207682244258469408514074,1393950783611626486326790126560417566793757,1393950783611943398976847183928390371090463,112491940951231476856105836152399327685547789039798023071834144,28272963882775794486870354901501699817022191721141090642085512643942653990,319700104471595153943091194796018606124,159524722742292014902809082823841161261,338309296412583976163744493639943430191,1583442398240398504550888891588719260814452773706014771,2198832996892690588942999855160,249065579588062061226827833,11419244819348634923822738732341294314419757118,6277823170604035631597923543973270124524035808443786436676,30506001937268728167673103746113605,22717804193944601282332836420132938,18256278336133068786508715369537612,30505982130228099601588704823255117,2047280961558776777804144056641924014841934,170157979098273340065056150185992364112,335650840421014144417936879519382741074,1393964076459937483353647823101156454408276,99392816817882364414091347086537147279870076919895,170161305344121271065965670033605107802,6277823168045515540440312178387181447404555369202460500060,2297891166231496493352251138175,281815159173344405156019659441247264898,908408510449559514822710734636619794593144952177550537298906030238,149555026204089692279617155246125064352,282479205333107109859773884090748084385,34401264547526212615892416237641942,3320217869284661518423789515975485848607549428015081850524580721339013690980671744,1860294019518878770185910907863251367533898555065634589568401049130502069873123587,8220472482995149183489541075986935147535139077537563811124841427581059069175375657730665799510388436504191247,282481720589617512010541791132667978039,60962263184204277929053864098239514772145081288704372447356186533984575812,14952931956412525974872703492370176580822606772175127024154435309881280438682227571283122353971533,167499928210140301176461889275188519247,249065284440156881873936720,140914881516607868120082921969425359189,307070978108810263347354061244096684376,43392427959809346441469823681061738907555108564007018457309534,136925250427825018553661136607278276960,136925088168548189340297745028731117922,141578441373957419221461766379475149157,27720015251562335917828260075712133664364003597052237136003054566459416935,30506001937269170889537469308248424,14952931956412526034174536665334882383546468969377969812620630565377846587048045301964109244375457,6039735675043562616890448749504177138808050806933817529526617895084452,8220461277709452435410402786055169638749147573137853258980263098479598177235592259826971724996064205365944780,405300585011367230224827244401633239376407309295358866298243566742904871428563,6039449347808773381041171679011819894439131205114404666156280195424730,3320222391860980663651505440496453708592925649199078662707468461172628592557400552,5885456409963186241374436603023764488711217865519796953581,5909976343366920784433604639620148770082661948947191079415,562241829092114511713503219603707911915229790528130167510776900663348365430610120716872961501093410480639]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 145418151485594784599142141759070293503753502098467641740537797184543369186339493862440045255551619360703111861355706914970783020629397108959724909759940413474990352454882126966829482740020994671179878369082513271325105745780699727566511965463066815645819861234749110156196022447106985704037549413753571624585096003858324312155897285693086122925953753877701163971303749859017567416799230762427693950752804354442980138962500776834214953570313649571419245422462423699141469460491223781400281010343103676036214604382608268244503731829740293404058472343905262253965824164733802753662975467136484150047342336723869227770755735692375630165099623539051554380365562641170933511818354404738799236647877371930356780362159648188770734106690745772792979014862087081435575802103636441589133570581715952585187676248126567014364808968104114896043388052718203363648651982497414734519457772169653670938266646610286797275634000091072259401836479530650916938284121861052956255916197338197672134824867149549771410012867989441702139482129194048880261710710234216915170697940675249224222529603378705079517691752477771225411784101184064278415284577840776731936228837719580802852179605677826184052301858212688895499538490294033902125311538343220958719383434531435834083954952983515185701897516143482904034700524150695613496355567574263654310011664781691175568819736980084937486591757040200841316732078284684161893051873546256098645446172248750611750427986831296544458688212908113574481653255351324374267832543485542015126317802221695603215587508013235677012954105547535643642527400768674503762326440018727194693529915504945990093035092912813570636438425916980352856806495599708937644573151557953146770344705776260936676073844656737861239068972178893386122587314780403030164557871216469790910188439100658090929062902352837227269221157181804099410219928123702793333376635099884739472396678578604678581098482325653003367872329696786534166425874816425644438912145258741069944583585757455994790283889854143791506911620023126529599467834466038831765161070058350019515709836313712374964191860609376651477984179565208267020095200764683486721396168937812653317986012698439366381579494049431197600636872403778985389025138130191878311803609985312047938870938575623752013486507181906221432071155640074032168704217033453406637539229904824045648046105082681192032602007203150489301062938680798626600383808892399902203852696580694668118126835551780190560313965424920981077388762039609206097260163463375205270467466243704545454075455547542003980506067895048840326873714267594671655611191158311318190855856498226368664404918079467470238416075131030057366306517624108961247869401305415559567055469167924655769522966288193594441362872070882003373159381255866756599131417320104598241634433520108019104533879649762301705932728083878325250437511815631645507714332894226376859866313325362132777390111432624624053266019544994810916339227934729808984023757021332636485985510921692821362136669284274604861800705591357367121051722099999209627752824017736154780162151748137159044278298838052100622643721244002830171407575638436738938197709721322659612)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [108679582438132583644675822292987697615658353898501749229593249,13266550590592356401937965939432652092065888973091171312291,2700651025271695100944164073113641032458916,1022704966155398107551549183311778603675154591038906931734042676643701307111936696564087628453,30505982130228099601588705628562086,11419206691770613081462167525221415474873082539,30506001937267399713869419969815216,3723878398533656491556548158134,2613518133384937025675110008124862416659130,37930559479656249565884,37970849813664483375029323817427646,394965892550104072709193865995328665066946675791428719774448526026,4753999269073784573876480516811,170161630466852544761167226254355079887,170160332283670170573570779131881923281,1393946129366549720583935413966923155219162,11419206691770613081462174756345092369017316059,19983776307063703400419200503657453464948482809,96422462351097976206504145418030847763922977307375223947502410,319034922496894649172777626191346115412,319035490642062547843209431309303260113,2515525451206911432860521474698212775928787,36347989616469513300632329734071253,124841914576732888309243826819029562057624944987173905704833562760588737256650595255821272,1484768762309636777781486467820033495605395628198241242,289791500822561956476607513468725765083,337644439114893452634860950338421760989,40242806535670381890522439967319006,2482855021561657932582475191222454838731744,140913745711578420824692271570599322594,46408252841306608067134711225609735357974847693798,167499928071442651478546424434592326632,11476721511386994650651217254039038646866111362757365965803,1377628529005738787540071811617385811125233,249065284440156881873937394,1121685669897631881449210719572582875046901,50021464246120340026734893918545456389522822193365324617327610,1372102919464150566638032043971118906254332,903490677260741857142707339915730238767500529828014993478567699455]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2217929187984240232565769809447466411825576147059197701452281773686248397108675041048444619561351483894653299776040346807810105458409464866861558552878734911039771761911235938321623980175941071425495104051924569197430625019765114214629611257651268982273327112943738633159963448127213828014554340925561140921981122992390740995588398306561597882836320410678497541242931585981213130960061729427933683173746110915973223584903620513611217585279204972822562528521739786155045453348320672055139923618871845277879970725893324244597690604957566174349665378578022850336832185303644304707433810248764494391308023415331703025667117670309079790872977976669907801472839256456187030236739677557532600964873806832414121222090983548942724851824350500798238083299225183817401137333306785505606181575610561291517139382191571267666085686322907166764394084572400055080326564335718076021699774464875174508672599267752047211979838091002899843617184089226895534284563480312308638284571488356905195071280267807585646238364776152759239163459410905841651815685348661407286006519994927052071731755967424352527306432015673019649829858544563843545758523601955587401331649264058830597676846952749270244179453618545364577981699459675323690743045232597781676033341939578656487279928478821341769401347982367611370256765611396948215363555191921719379823869065006630873365358659799168251500028559789621519590784758738792459614133357273780157026326710042843585607434499823804658012915179002509504856556272199371575054197624011842011840465461946012295112027848826646211337067644222087130667850104623340963734942498135822339032804168348757000097808433291204307117703223402103851279602338702821023247542221523310202526037991987191661833756790859759548200257211131288905966558423443762064446586171011829860528373030709399280904736293790745663876391790830741518345739107961095706497729071367765710712395518841815886206008411214353656305309845533880116171030917497870878136760930016662511202783544743683170293106967964409378528903260966836571594963474902462437139675712398627905680927319992245896705579317305458630330869712507051413028143310772112606241160866473804093926280904957776064281612193080929277692223841437480052274532120260152551919050689262049835376486189200344241554454049410182689178750737437651214618287121936821248187879356816194389839735524712662962336102113672818375006144572127550572043486489561835026378135251847065802575216955694056508713127606784201215965184353626012541126350639407677930206225978691535720005729671547667789461783428594312523581912910967717695009536643995359262700623475052320709107467717604149420783819863870997462055294876489825315116005227195914694796607266286499914344312100291572933468977395347290629253465536875267538074471443885841940204878035512585162737630623352991631566860734659060667099705757966665024186530384126866970328576977000239920039400686485515469950844474344929049518106453886306792176005237449550688123534372772547253839470861549989012189229606406114893766684021295597913819226692747717926769502806767044)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [757359293198889037586686369117751731524623981351642126,30506001937269171051664865461281808,304679709065221345291772945,3179183572912907672899575456790,249065284440156881873937431,304679709065221345291772952,1355834505812867742546922933721295384847389,26044654211032669898192229187986464,299844005786754032499926052,47374950026685372146725,305886569966500165568832550,39025822326019093788656047695176745,11230806851218951883174861195108452367393095406658886673453,766335836255375443310293401360292633074156694531580974,1643409642070041562139093782897427920241031107037471791,30506011848043778176200983613023280,2693952183352340894953517917233,212690516020836410021160769756261557298,1305097952986920271863353293975010547155828300413772851,1236055111683270488197654453512067244205109,160191122384607943726809559158115476536,2314074303036024007701053567077950998291518,319035247173919140918604195990038225983,19554471406312863212814489019360321,19554471393010547054268487536485443,1022704963423386583562622994240458772729008993511450857169064865804465975092257368020319577157,1022715410064646124538647830180629531613694497222054125078744502128615252966764105833895797831,388386084032281579677873940892158556379466326490668712815772673099,244594665544366500001632861019881088076,2248360270018290800717692249167,941986672533550431836393777442716497486930,2314074303035954681849928360645292072739925,1802608756779077113044387505239,249067055327587957991285848,319035247015451933343945585107155919961,136926061724209164620478094500014072925,14767376979867085314798589668500575,5517645509723312949355537062510352823221080551680165651557,20527977544850868699415266693063782,167497332071614554076065851949775332456,46606769980852931309274322062194451936825420436729763199558766,3054503475446332511607580072293350515516527,11770239292735098172728945991197003846673093949913727345787,696978714186151233517111390524636616238206,167499036239734082377448082870540706944,2177940751367316266693816665352112299320449,25962682755250377268998695906452610,10660992255356860966833104092456418556450022531,21409940550683245781172361810811812132835304581,11240670043142655615148938080450976320584164487,16815458853089688723569809985718076696085144716,12993132388686382321796384035467195151313648074104861496367805935539109847283777676431,164840985450638665220941043397907981470,213355697896436433048910000683488158886,38782482959815115313539482408297639,204621425485473173642898786000565763412912027313320,92082409354674311206896744531566111779472290718890,146526646176809586756119262637986036137629187679406,18956989257909546419109054154539611347342697648,5278692396346439946563261834417,25962722379003040868005932969010354,3410828216273631230676122968560822578440349464724785251527808585934011,26044733439196364627935388213486782,7716716700464342725610019194613218133185963202,159517501897453097896885473851262936259,1268706265006981943353786924525320686838981,90623494783482778696148941201807821783512539243725,697478645571588289399902668114365774010761972225451221,929001310151319798445683362472602113156048318176237215546455753256012945457606947368182850805,383444347321218663648962648373470980753930144830183592505970894076,14317775400159909676661431089548881203557082396,4275589903785303695774838120735214135313436334059078720019965860153923792845896158482826289897758797146400053,115889975008324198081929921335370275698054477910496052789652630846777105715524675889046872,1154320875163365297010624036938659954206096,562239641540983946266685990309039112594183517498785529002073501141129276306094022703896971831627365852579,39665890229655052833692371305030773927210494139660704070034614659049532780129043804967696082571105947800401728541393930003967]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 944458913322514518888594416570690992589517970820011356245746223390965663553569935305613794073148466742109831264846246382135230531075148771968392493407508175865123073406771028748594955837089359313863809574723195074994004934507805537936788789455287652009469247807848773661765786485446829529737320509687268765485438066599069258630662138403745419212351985177477612959760080868308667368159823017765905452557106089104475946621655155528625205249777390215856230381456049342695123496856083386729338995368073199165717186310916932657425224601756925590142102535710590935483279165193029428770939762239533685860060863256193446841096320826954690472740900251668362436218069056316135999572546833737878612062550236282646585270100318177940838139312091502133257225982701742745402403906814602549190174041311100422144390557118406550757280418201698567509660170540779397942247336018293476097566434378485731888999388143545309478137386966318574970764465674866887903137671505715862765808147787966326968152175438775801740904469755613158855215628033313456837402387017165829659641411727664102860283067484270817688093557799834041914201092227287285785060200999296470870860059038665730495609818110159616187702702483383899671535204771509474103913771768715201476325920632086858876524153918811754831192731058031973011092087393403277646210123473696590505355805408551457020872906778513675471380210260244490299427983580972327905565260141731789179987287233537817627077119937463515114433451104990429527571207929358838644685681826251416976128731256572652565555383518857080614043665478048030442821646406746638076892319056281648128065751443154037147464902015868827839456049611627036716077085362858328357661962287590254848366786604273894668850981603759885004311989534439374112674222347890077951206418555585206844235974952837631914236512598431983619672674078953577030272511555964181854815578909483714974853558848891284244397348796392881260544156045951767454951944902750861089160259255532325821827118768822028682885852648224640116846658529989850827835649093259963461282558068886671816388778947845506698991519157788077851167274075544824031204362079223001621216537027586071786017896619279230227676868336313404298935193978085572773319701461971963506966148839346799359420513098193989911312451371082793518167332428088556098728943291088665750942406207072909195575009933679836543471410490185544796676797730251691638912563445813372330170695002498193962062572992497458620663437456235279988408083823899546205280353151101294910247949123670558504981278075916691689848851871546349962761334673701927214913475934304796578385192511884758400074631535888603828073309321466459510585780486553952708704959553128298481940554207091240087665409414070168594543519546981154297396455555707187192589485299168088801121501643049409486187835118209266998565185412410342780480139770621520642708072611198260417887860845463781473393107313691239832312256078309220866039591967083242794433095277995504008374631303907680999448678501705925724732445466217766508045569527417571406611233861960532349826723113678399134568032779650723664381514685134647463916)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [30506011848043778176238358954288731,131243421510508888788995428740237994369438346355016504238267886888189985952617042792491280842453263964,718442059682053428132156546266786612740436458434504309,1043088256748100451861865492166383157179211500267102337832267797152390815878841327081382061704,421297581372115025051523843352667053280404342824330741599663924894,281815808517457224974788690034573387423,15361004705546489107973874602870368006339376535253132048527022790417022664849350043322,414715563142701476932694667921436118182164325787990704958665959104,5608054000435664958336842454478026641333698256835825776638480463013611,5608062227958451564367053229323939428086223170515153944537797206058732,8807596923402910697563505546766121917907864625125292295963877074953457931970768357541411101424346629310359289,1154352777203310273735715086635880154146555,14318232740326152272909852840574685522705557286,1225162750762222459611466916202882492114780,20122448164794624274388827678320507,238743202656196489689079785056491173263039983029336419406433837611204914225716953925396389,20122448155122922497401251033655206,155295656000796334953670617793473102894709242177453,11988825481517533199966545370838726552557827807223318959967595208869911340980912473359109972777221719281678577529256227876885079498909387683382011855,72151925796941501508868743569750167435791179344181901689578380562167952097459399850054549313336773295626537510909,154931306425714159255205630526506189789034130745343]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1570564616102517518145483371673071118934409280047708064275671109386548313024442444845921404494847885283475949132152917302994565074957432440569314642613989915936993197414351088518550850811577622528851839707085038399374924019249723038251065600354799919900048665082284129493570497202192278524665281143208859609473444127672440094202629400512233792538002601446366226426974045257661340331843384980019155587772802586215906933982482708498759103889666062100023289854857653045521513435330446228200756803733808230313332281378685180026417550878622541180291773699119075055636270652514118776493181633127214715560920647477546967855909380266619590049724846718978391189279671281177807600807035196207328642834987745766426235216133527149033867429425199196454207531901709246652569981005307243306066300264916947902212974014634113693050313061085198262964883209550667363701067505473886589363129550888076154122682821463688553364507124944367181827328292298033457305784447090635822596153459489302857840274474026619455227832615400061630763379883385911914118723197271560858216117009799409469767973211569327767503801678536336733738812393837443781042528802182333675008395481498199771375271059025476563265191866666387613794903392381919253476664589943257005620156390004331516540336157259053885418161101056738361061991152470085444825586295398274870833947918249177420926465061066935943310678327744646374842934528509582293360436824819718482574835519746276686528238698857018359500494597767987462959576513187938920941841797530767939132832598212736228113469387358479132330568937392378200226543825601856128986170775165743197758641549683570742404158942050877685558781347299189678782985316035454521213974326311962471724647473726809329198784780561667721448804863895262535062401050020747827397796866942370310684474946323534909561976702062001664940028975839599096816130666972661969558561877817743998204290564837496078587878578687217810354961143464899018719984050040195271715225127043715195046334947007140356620930148055900332478954251321223264082718233479429180575083983727169991611607599011285960345000495834144593600454530216008927726215386721125944274142986507757335239456459739661199704204500722542610234898591316638556783517178690018619033790457875517400289216007936139373299984825992999360264750451732013823045280845798129469091711979815433161915832131933924954826811987434958540105739736713729460325325020566544153492027681994851990744377260920322380775700986854953130422263146190568019726870955744109493320114868341779186084030021507413741043941513549451448162216532161967411207311685456132626153537297468419936525532836444058492329038589195586035659936354926374268488947102573528701072329058954026579031303773372480718983190618521252576715838586725715256293704620346322846581409369223798008173420837405678089207699426172304735124349372855156438828556867946975517)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [20121952922279871530287079330162703,9724170377621799857396085470757500937879267344,383586917671734447343533315583384641012424284461545660837363061606289743915048,1272175802041287133843803425321822392482149020641896490,278534769492774297749616595540636609884660562173391359206819013905085399895676196380846137,6081636782146215457129159947347764646111813259002190276710,557759878650287749420164957030825698618398436660778182304160265940692542726357850908450213225775418157230,84181968625097279055120613591645958767448942820322024163496616421685827673400654376374974931732334497310324664505,249920907941003381356293728587022641338,47375868754414164519099,8807603649198956252706227426115294608118886178904821224139675898672211732579031625777556203852083715800934621,8544893441282695076510051714615567687172238455787700505579205932469609756357474838993252760266989,231609800817395903045746362642398855463942286917178037211345706281710595385608,127328834552805052347631032982700581657472825881655513794962862494265021257070175871674646,980114247877510548318353347471198300416279,15361004705546489107973873196775053363296064675470524309895081290117742841641753487640,72151925790215705463313600847870818263100968322628122160650204763344233343655466650706228619141293573551104829727,5890224128713438376893355581277989702860749226047118734728969484479593755265543931491917477980261141740824908,96422560451769064225684897731690993438369082601474037845174655,1305153123558599692064260925845266685197276701481773449,12332903467746531416547970982717836,591068576128544780360652747323393371634001341187538138641026093565279864028440419167354664081574663919454801262389701,1523600852026725780373125233447983917875300471969262024,14273598617381794427711514460197676085286578639,7847131529157272052492986709344010411980790475678697433567,4842033775645038840714467473016489380972785844908910783402832450688729689630265827014711621050152388760859562329977760232,383589237251693270979861956589432140952693692105606441861504651524293456931305,742387302508082941544005708663698805271051687200336362,178639515711164565579892011412050190084516092750579637725364432876398774915681723710994864122443843876577151292461906711458880253864450304511]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 980596738521302138618673705945670923665355786660180426366667848274484616339114850490944772128601192635763092873845891755280773636527383826278743686136252305113943123520996305248146018362054330501465300215045209771727386947307339468503427998613966081981760157816054945581064274148858609236818354661771230877142580042358887782777634332200051611789391437593436532077477516972416911702732905413182690910698988833013281210972059424559266804203146062602850266579095528655130884688289201892698175889435396623851245684976702819588174007104962945826640132382677895544516836951992018005324321163896242643104466033687861438237610965889271083216748465198902431738854698656888360021487432761428825782994691962817641187896203095008095388885722329482059314163667124764094916892623000119077958341715265720980531043284849398639028417912150979500987610802257852748690456420955832492861578295771207522565509917648761541357427055852969414377099466978697651593126030027262655531533089541589436636254692058308745907027714527943097061768304448992467534553246406469207990305837031802874885107993746706666361062552672131220219658415852423905138062562878467919770900291500316975209066856552241370888287872749172137001507222193816920229370288961570331818092885930099428863717350867708616954686953473780162793914854588919666070155682228877017366037568902928587452134110353019978236876013498296761976010268876980117871285862592130072932310349504638861485909905031710560678936895177720622400603257849348439363317188355839330554088751991314318814644267384771979478107885795700422680661841113782130112152693770050273365970724084985400170048285504505347770661804253134742270891215896801011623256954907175688831735195486986154196053884354651351618762547320208360428923088471406914840545861228663891598522805828971686899706158408878929597320343208239990922336006282929802293170663760714360349152324351299549536627248558406315746719256796552082845037630197282033334713138035200945019792491370231018589890916069953347478841933202886026159439037087557848379785254412209991771797568694908309668684456406811480357332943063625695122888018414851576656824945349711511979487490057713202554839883287809736678978379457539525289781043452087228855092908539177185035053398964259355538051437371100106358185702546066721718102772583112279643472710724937843648640348977294101973929605274774803885491076898420591965295128156364198792606970064389480234912459587889894114538319158591549280150884375907030451841621761395421830714758974868363622271445430004649870574738628443688260047640384790266741788891973345870642489489292035041518917281180329444948320011650187192271035140200658938649541319928031024465835283080247880605036963634269776924257580817271889168413371805612930893333076928708319500536912202638722131411677077513160578564405356300552438225104164377929652948525025952459783508261765887243218532076448569689112828)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [64283211010461256384991953863468764917559385446824794990881299,329669314529113709507766067627094026822,422943085929430229801420823871104943019620979503983381659962354248,742387302508082941544086887828177464177325070990977653,164843743828624522414027886624747858573,37930559327922571192978,455006021947402066751005867076299385007142279253174995,303082807343615355796389689979729619740,423416289469501319599155121775097640982959467926040092652950726779330883758999,168166896007538529021216730786583554975,131243521708234492729697040112544515849931332154643851878340183178666408795924415551497184591403396000,92083792000852692054268268996832419083339674168227,131243521708234492729697040112544515849931332154643847128281434105595854950567056152821477542415412132,742375975870393627046389630106245254077649353723128745,159524722504614782244198385374002424747,93546453560108005466929032448054717223269059636140,1043077812656578988831793435677548311440289816828558170852613716756388196649556511960871840688,64283603407151257488416463412353141407737340894504801874521010,18912295178803559628050778760377869167207295923,146232362140139805980761949803211500469,370279908980934559328804843634302840717400921511791572615650978754,789893615245412099867393884234611198183363534040894819980500544467,1372156759932353992979258595283583503969236,38483127543309987346249445604233871195617854903999540316944742793637272817529227459444115182925372578726215691255,154872262983098505893143446397320473595,718424521662405457300140047241081331401107716390792191]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 109097539468305244855470703482009149695345062904656781802488954187228915587063414942204367872840259713445178006746574218316661677578533452321099250072376262003403796925094404635140723242534401102258412594925972594137329916363461407895503944720225309683403173499760307012557921047027481791463675404513668262853114692862560671976507901945695027435894806898552423196967630606916386152353091091836043831453262202202258174306287085530818856479884354047008568063487951370000814044458580553230136276150309514736335581904907968469010371636968988084261495959580162279006953919939995452656291693792345484092628377957894539892950743279140059588405775396770860006164013527001282569931035005949302219433485813526124968700622856164539531752130881263608145627555299961567507230292887124775957641063157718066587980273966446453902631289309196806616414315152905451424944934744702517737842597631594683423145169066226630819341109843444163570977733063776079840738436766844362619648457832978921992804892833759091714019212618419602066779680646962113978240369249000730186492782026520878222672318337447787961092108051186908230217145370635225647144891366371085305831723941631287701402715313647319833848080545881727918017040871358063300157627306231082094039675283233119804766371147298103600940544034807402730744552919483918419874917715941717963485281791165316783133750124874910176032421629969628269054631706024386142636900888144561477806842936892895495182642261994120616558978133756810028223672375735704851343494153090159008000551725831179036301714101544882083180292098287509991907395972567061600417747821021507928486025307847405433784163109203583738714217705340536876194768275645477260100011452734054596383125020775287090803361391298409087441367962783344339843696261047899501289106653049659812800711155080234483438617276600303046323033449249763788027579723900964099513726145668735330696827044736228553528255271624961128344809444223078496059705583070869572321309815494016819775853001205804258606422743648187515327819616235054835134849119912545599281729800263937369756212238290762841074805716922346060223055398142646206073988629696260353079625303382097159820196271491242293172092478053012281608202367634915785324737559990214623054578819725840609310682251378186980632253614555610152007970614991662369810797485135757787391783887000601876195700477716340161547007874658793968104897758493077525324508824223902561851117330263074461966732346269611654189954826486750708189775215499150471666202118339479295521204314462317250556393469305037744181370838168273551605069214882066866454753579885907142695723729511816080045244096199402379050583547903153025774795915789234323482372074341182936794605847978631521884420510449391941312447179332380430619853973879822973110927196269546072782463986115171451931268224402990742495218650746838622256109372775187060673527389201548734270419636962364928250459070962382378633782896230990)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1955681866176353013081424492061828052234123314495513783364213297135298206461024057527456246822,90622067366991409551561234143828766360299996228678,231611899015688489875482639729581504783208662744191635094467866546664433527900,23059662072136977555857764647288069954489887839,1238086334658776081172139715714,5689302976178336341457503609913122485403713321247340866693,281816781568031410376396164230807235757,1263250449591204028489665172058610135903454,10421715058348135800443806656788953885500821574386243349864,304683694895105715256175983,7563015470566901302037904264077732322508498997177543103237028867222904,11419359154222703137200339343394245258229951868,24848996639059917342424811068931352255734936868250873620307522945657974174,131243588470063516995412544146802551833009018708584156573596573281219020426934843544082490219598818769,310727143599617568053800403,41784803261756844157191684349394413497424404018407773561171413,1399400618393750352799647301891772105371096,3464723425633085037719040460141485874368178389509518830942661418724826,47375868976516587597287,232513653424572286419981846635537359206195402290604282414009351000377698921970,24849252793112265745112166299018780185092000431523925145300696777588583930,381799645668883402735735201057378442147353415298037464972732247551]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 31115719829338632464536953867557456204057826422008356567332223217694421569665242093937609855378045240239278165840108245383223110288937481757522245738668967768752677865397640305699086766575884159531796588437562418247710490480218737772658205217848240164396763972741470346312449981796429411166811039422319345914737800450753628742977564021790936895381759120784627458726770613671854120484410277358194213499490278243716725917898174388371257888812312112213884634719808290909154827380188575333205570349833398916549225326270559244011147932017079574377431128954270677434759870482068725409576471454679250718075601753143118863011579415192007261318456167770098657010324549651019371523563194729145344064800198827020182355469254969690617076973189243754946916373729406685306866257690935624709466951605677599177480303482290407032399710580486775027083861510750689326482849729370671536539124227654067731605915163405148954954387654155708883244939539069590689266202910828488935348038191010081287994972878141019077659231200145523588744044210801201738110940121913735675500438532575134938429948806400132542659913505620809108291403796392403403103954746107373845199033132741092770958564508602852660566732857147697789219928980617516025311433002315759119100513133585801734208530965915700368725740467809045752319914660066703088274363347690390546236436054037274482948753135805223449009270502922626524114242188016200135380458393476095325865616291803002195359120863256847242611940665012670724128643259482302072988460217821266756111022674073563290477364847811489060087759198845449171033298055392019402857521490669885427724934264214134623311365154256066280336623643722741700737639121694790237724118088648970316140396571663289309404219583044642311195891041948884022498557039731538764690919680884634750919452045333984698375989771596391684419181900936032950543806080155028353407483772285952754309545174342802850277525400649403298032469640709010329388290149075349987556506957818699561391040167677722417640033629593522710958417380419017171631134887779763661242157842131127463275816917660496419084289168652639857576441216424192672714910949984870365305174501157912440713846820028341286459648677915654113023598663332950077421360783012396473479830368306243060961812275864786798083922190278861666492240455931744894991687007931955066351922891217745477846527529197744209155621863297606800106694522136213518117394942159739961893759789606736395877103626964169074543571716118640397085402273814423604936288590278746320143415581975218417511858309368300888857582762203083616023050740294061237450481956554726344369007828672803938617459596776742349283324786724902890800363521316857433727480889148555580788605102430654798791492954915194672582179745674329718954562192825642023212611893333604452841108419820746999894408181036152844965727968093339413964028485696512203424054904359114473188184619287083164)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [25732514546071583472415834520709512374028326976974391498919915450108849713,521922595676969917985416964946429664597287286308568156385983727680296207867895356179851280151314912882265,416363076421755568533957488977645265887514107243790423416812187228,1875132595161243625116911168210765482212017944304261077154482689614408713593532002,124241957405901633640371847932138683330140999626378,6147486614308001453542360109818280386363526424115525642809940441149090,412535050651644562642919260233582497237802489489899242354017725847836090281644,1399390646506503898248580027377782833032903,47375868976515513855690,62723560045841860800212,3464766215180332961009675728599395144037277452854045839720353377136355,575683852328206625487368524035201599821510527127515591297820564338398810064183481750615350335871637368564,700482399175885653210298252422379993181732085902192374,204720584246876503155728288497410027255,664559418967296278576195207450163157575759900577476374,141578684861917543494212716291667537763,16020937708524718350793095716863344219962320819658672745151542249218244012520392596779965519867750,2307763252260013497245140823911,1393964075891792305784751570114910586777449,4922353070082393895314600865643,18256159460038783658699160801521516,434248607617301776792389181519626814879259721751037123973311369299222222974847,170161305997829789632150689133893529485,93546141218988185433327597893661256209047386435477,35340392539019986125906693531018530828469531936151171518843894427042819992,3451269785193657858614021313124261439654835485910350491838234587869083,7871450893381710968564447628062401976960188078720916697019,1075146929833856964441678085903911579934559988585634925764237473159866751224704433169158040256584981000142,68544509339114329170301322691667026380948276835668427288202431735868021179349203667715930840235662259931000188885,304676610985093440596553686,249065579588062061226831835,90623450013193718450196009358361670558713367015388,3557364593490481222720537101435202103824168603432258628057829102635507506232274918,50623747172829768610675276428849714758742094243497532621369328,697478645571588289401200742338677971330780708834226162,1742413216373330788728028773611039539900408,1154357429501295520942303970207855879532538,10680884550280122145821110375717967163670487021118156701275230779884346649027347279559272979607551]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 28448422614605873658197763589783212681830178942029517804969803130428685409013756838065209051274573511844625467698842448669029371701883652410396977450713253890402438924798119033992337387126991940436355848861651682089191603121328813493523751797762027442768293692605766358074293238469533344831818820801026938584189878379099391152954335811341584017185273966425800454539489582879503471800556350392676793854827676589933817566058589363149587737192612313382879458563441006624830388252155053370972201163773887743455727756269611729254640515445770183497993133065100759835513528522327934368253529150753465719656340589524401795966603628389572807996525099362773429494550991685789306514632282716250323073615633985589214961771242677244969333061977048858580662958507190945342431743241945970404664959796944487794278354675417634602664677834576467879855362735771151749724018547154025309488069901344763201548685746333134261072612342840359079177673012202971705767381752456058397725185207492861395314103809393596675386794745823390786961787770847156135523487417077656774047135586860057977688121458220969439464144969759634736733336126196213601372257861194266897897149840756450135371228325864099411405990964085536645889128258179881746958826574814809359868195115122634036958969688753111575834805919046498889537661866810774529044929642984379400950989700667916619324248917412538688004714994025142026766359765793511700064721862873787872858252058731811997530198518013008219629598270504997327477473591579042212264530566677733633370712314469439503655212319524052230282846036484816373720333840121726620069545204158003561345397386372477887994659408539421203461912855249916381173041618738669519661691232794184522780182812940180758044875807892270321638374220797027796147538436139588441242995122927548448857977544330681471440317337281925297498230688738832478713440841948398114667278346780246231638616167405313405192130850154607690632119040789503983556514347935872217672082589410125190958012878165334335648366241039312763255793298391163601160159252712068476583772460561251649114913785498359668538699964780084257272938571180847906872098986662751332709160242865502568851800637353641152204969770508638079939198714603789331921679594869493409159744716444153628103095669956821060934590306784254787865127120093779559917095529420430425264693563918942780693518503005665780374496665328160003413933691049520340123535416491764109213000194872832416250132655474722454408389261860083308884361197113629010597351654147307054510781069384932853854822413946979077166167280021032099109909791788910324133627893935311986103944971830125191051391548980722394638110643724590700670834175899321604346212302505332545503512382627168612581180671929674761960086075099863313158069741093229435520649638692680868736371746117379690535566277841973376627350247424686790248837968343115915118355682810829353088717157162161318241848947311399996432900233784408809194688712)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [227081481517266266646831434463406552849614405039709941460023832068378100609038,1303818913796992091777806893961417185263305670523657199808953794545295192218798267821730607131,35339502794956172030663292969034309049782595502793208273476294769549815839,1307902933732292041437345654575392024135310925174752815496972158333294643660345969767524970547,7847131511984538589068762641074726455749923658084089638968,127827493559345588283593074436078041597372123470213455010928940309608827474271864575537233,131243521708234492729697031970692331534980467356644888398954769672169708999011726444013349648518459475,131243521708234492729697031970692331534980467356605975917682363078192608019668660307822979643204546644,3451243452299534240743516160160511919853998638792356411770401190424661,697478645571588289399172432045201039713819106002907222,8578353806165844613475769532965375800536220745591517838869871402695921595963375876017742886252690,12677928587229173487986414861765784494454101719875469488276,35450335162033302888931776460209357410216496857429205109814269211237265560,127827493559345589056588650464669664702221101097914977992066968923481652119671285125525676,10393241726928774854528493165778661498501771597,1075147476746768491306204168107622803564377168475968243658183387012993603452773114537837390482336236286342,1393964076459699774683456567123281388876168,231612009443626742693765138213514653635464963389207904799919798826052937593236,1075147476746760334210480574787118170984743064320548915976398008915732144962624112935767390909910743101901,8544893441282695076510956450767642300095600827779928909910160421908493126000996990978275460886999,159526183798851695076687356148725690859,70000434587307919218116432535247560828514208104696164392287390475188935980424560424614131439828578807,413440118087576738836888113733388648245189330020502319994832167261880082510335]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 467230655333822682321726019978848116954003900769169034216139543020112118609075856954353722874661818258331955984041170003922536546162313442592764246148574852569529041493060250637485751468941399377410777802151491786615898709899538297379717578369788986548101362747075443229480066865378043105155720907319984643498963832193026582596239661301554969225641496800281887095264135637368020186545023549637100299684853520129204827321486135751560038588284346533127470435934861576706916950675175515955977422955982175305131270283763637751688660341620842054765158964380010385935866142405924389256149859039865267418642323373516637685864270818052651104419080072656944988462597737934614790794011588915808428736356008594709406527096274380798568796088383906816140658588166571290536822328470227097983115399314990513749711188254712609341903405369927273195864719093736888420824033302025353207411313435368186260367038649298415778774916251824107902341645030164841339669035291449859636095330683131963151960995381349783266207895566096642181958577078717824053725409209204977385643849924727967608830721730961564710441452724203616957260766754797408072801126548747560476706061255004388103222770754610692382963745640286823957421696399330763214215057738183375695611963201951673250674719415019097332965866487470472883779205388179926284451062569891844867243357386440727781432261197665847433064216055411135327157007346370945917988223707306281037338771630882001817983148772669149798801732054362750907266622368795835297954087505710422167562727416749869849155874730531335220995164820092369787817944281267030007800043167117278998210013219153860053553953050629495815218030738589059497299231186961470996013246779957569043175202703987027242372796187045673779360851902012970579247104233284350240470612969377890420604762009781860424264056087453432351054162432642153992388976593734199294671552352200535030514256793258676065341415641385151974049177417720596951363947258975436499676107217410373505417662408124208873001826171739872774574172016055650885643259470094802225446674993493897296824903792677734868054725562654607252543013805660026651984257052637516838883858121542603809134724569584458033260502546562561236693282645323079302005275292113211211789463653409465332257507162499628009179663287433797586140656754164622564194912795681576990377207773428137476910742252504018930736493591540953413991924148598059642607446989603074873277307178997071711816239127819742464127092214815115158693102568317536023901075537316514163365374628053271308021402587795041615383731552217163837850744068685587595087496049520590470383139047789295847275061627203901756731021363842305173837503348171520475775688621981729890835304718240707624397529729009654172803376082484988804907847014142282202954329304155980944556509955836187302247962235744620007588887501021995501306736830589)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [167497332061711025497335213353482367517,8578345645089956413950768317400573338610283401366472614122385531048714142441973610892959273824943,1904758181786372191294097744317057110157231056650489922929240044963866075006612214,16020937708524718350793094722984903751828670331616940419638960336693433596150959510232297319281406,131243588470063516995412544145808673392540885058096114841271066151800708109698625455118584791794037699,319700104402241497080645232938407539660,8544983082801533062410518751391471350719204503368655724824315374903445903617346743136430577529814,16020945858162050414479070330298910326237901008068373393709846276770812453185486373599247465559001,8826404067932696294914159642862452936730366615164746020683522771234891275546278483662830700756772336179917823]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 277419807922797305904449806229232105714490416503126703028590440324557276276072698892979133214731791322873319563356893738855905217506793502485968860377006038607402231597170947858471331094712296719255629020890351857430764333765650190298777439721390062227676523581055579451045890341430261994299735774733467301426364583689641648727011386114459250003783686429151825540784491118599894398961509436386090300598383093839960129950686811808383268299963186748253860178179211398700800424303532183400332602386135642717285773457014923151855272091237110364096554686670930552191765051464330507010435194349751214272240328894640416495605331372711267556374921475053154018962199753173505341357742559461881990557367384845435287578699514191678515864565433159214374774241124692751507797698992043233256245550844938482045037027651205548287852882464112075629591238124470544898978121580265625624505830921644716106520861079607668961920763785528424457758350899747899002676399542595182691929135352935892667803613203211900922018830644276181078742079649279391360592217154145485526347631808050797020199843540069668278094785730926913505326591769107377372727585744017481697461416989982785848366726844901869023766809627589969047013015789048260226944533982753758477580592032942494564997250445966903035277018582629608020055241565777141018226198626115909694959897505551887080330881245512872965068257416580598757695533699962548358050851801071620393552940883677288636697638344440462891969594061845705450176046490632483627712788928650549248949252199498676588433442936429192935826419814271051317813426702440722810222076764560407726940055132188777969590693464186224156715991890006188193156012749011879342282723061023830624756805290162446657464921653829022115280551869332246505348668122881231679610431736489714289745100618268754127796164063678470950516091260944725233040141796802686110624891089665255550517872837532878925965806185146441896533949117941620918085816049243481390065075865630311114053836840251538705243224375696942821405508952531346150714989351347850956351386749069381623476590178285369177302930020723029823099058157465544949802828034917765823626314256460633869920927161526410013257288610817004027829361489613585101436809589973602401081329703207828108386321638643674499177711334890620616011286931658551859873077753636386764979442745807690693980756258056139343235893860988165570202244924892558320408742518767622801127713350609256559806394730333347256232890003463218747017509591758252131867371073063167319720210394851533323065248869589419075805766785134212898030926097069528469057373273675474761377409644047997239897233814137744442517983735647570417834046584012131247246196111175222615118642671101688298896148562476972591257814236633304725912514618867246743925269395521633009421799181452085848936587062092455150095214438294886442480687670209300838927750208317817)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1077387221388715964405216621310036803537138194252846600294911138873064587746394224860253317540085273572424,694494260387900759871074995345712765590086662420706441,1043088755224796516407534027269466717617090393477619107034218104164509830682248427031813534931,69453588535388801925472232682313006483260445134245376948582047156635012939086277883744547462302512403,1034939117892732830431926713262892308386413946794703785221348580630987185815589859820765820366,1034939117892732830431926713262892308386413942044645036148278026785652796155385060081667257839,70273907754911019398826677043307189023894794096000875957793674438513628053106773565755063187017938431]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 33979817525490034301536665598341069960530198997213032706488326952513636578876247927235786114394656827329325356745609876765573914063690578434768545670211985239442062250010770938989078617968547265584102635514520774863579630334950417356107156962400020967670727280575543502811234053639694665088053201842511549344388406394528186569454232161628590247208465990427746979008198797237627290850103488933389569524872674704882255484723252936291002671944067294475306879552803353353808194236313140967301231921852721981165081919511852728728643406717306469156388412580902378339957982868943258557045079306452806045001355329869853522155791025960749170625179015598473557851967809934417159487321342934906887131998162721146294802240896718601532072067793724722247073739026611631413817143951403426174697729490933615843243897147970090683412888379453742529543585414515497020206003950270522353091732353775076281570299849375522546820869007748093231716595112542337993156119954091897632468526878697639634816689618702355743947031834279440400845236809253294195404073816572109972841777719121020778588824153000408983166785565334070931212427601624106428712088241473796836963410336914398714058045199096929341418868937573860914067978065405003695162498348001869775257168328692360194028233554808484365815918034850878227034743384761118092263899403974250072392998704053549110004224085800293167422220894258088419065321717713344780736556783072319413174723540921748589360113862760999669053412574341956121747340822433012195175843614002710847813010215271989986472757544117721862440638620558045057277029219416361873929675437981484451078236908124179779169993872442142584161914253498790184328069374551928098072673909077204403385028862155332176051925849714775584519795845342423733364059907685242417837773652447896956409258605641536594031765355327714022969212400175720519761824050196245232188346949044945607454912959063589462238610663392960137324264846661158022202525914390112346224731565151956621846816540840913272032022371444418551208752949142979221684175993922018738834452865393564568391920689275601361451975851030160848698084098075221415853213708146624438926829225862387588754431176494116256833423603300203235641785053528872373895068595342235561245846166561179668573878083441691661494807517449492593455519681831868230133231519453954143194568676870722936208451832874581579663768520127943580583826403839655663625974360837379762792998030177250658045729167851205942075923923805807640253379400621310684021041806642323234117540529468566033909883646238172488749915851700776923491195342761736269086889828654973585842395184000025673374548699850836872114835359618554193257018751666988464608025903378950469449565869508348390623907616517421507712007396011746593288916906419587499792280894213287696940863724916)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [126335341539640238089834803865099158738575920659746708514194095066605203420033465914078991,634614710180211368933963679220771875978551213670840190,69453588535388801925553773833625113230845503321633885465577230829480946894905516883885322988458981260,5051647127761322206169667118543122033279275082064413112211,69453588535388801925472232682313006473386814992392114343509796788226606639689761985786213908768471002,69453588535388801925472232682313006473386814992392114343465135408132967308237120995310009194551293920,69453588535388801925472232682313006473386814992392114343465129955637862507866981194630073276447176703]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 94279304070046356653737496751365519063971992943119990371945583423573591768769360969036693364793021317857693437579090851532516267846398100628211597816828771223122903935420565636364748696128940881630433531449377081011427782075054813591071869369427032974577250536084994480486449216671112073332313059487321008609678811221374252229608827192314334065907783689839386539707529952338057175519625451052420852457996620191107030415629278849974510842301413158304009173282493207291890990438593542641754964953429213076596250537460463815451074876088954401628395028015880638941906555692384441998251534529270066841881725562765357456707730466850610792888501669560683746379146243505508950216670083130996443663027081478478864518703767519090189251274227421134632451270298893032897006603756979116981848143962509026390937121988574569680482221819176272241620732531120021971722310097634731731213106253123562174709982041340461501856272894058100320326364851083552563576653014992843142264812313170350258087815533112376440193224270782276171556535885721256260731339664666730534522034555395738271578139204684646068066142186988584527076764257665616859622696735675011431402486964897942471638852619518584032172713764038051397469024789359083903022911561044708281423795786733924935398676059187664457240402220738484076831125033916837528534976219503016622315589478734204022197694390850963953153612806179773071388987271463315815888925063687305191119057367601802869465583016639022648112441505461509822569080550851898051974548839776894978139505876345581748393618276080410112242586304263031292977895213153338858814824281936262209368178560902215812115567908156126281486032430618012531254580057861504649723758693690047926740195924003876824313358234820217397625356219300345691948300095715294390829989491550105758516554559396927626374570944103306093900310038132047533434546118554603845873723219063914569129695157451939658567938604792372612393221275077536622763622665581789308245683573643059200038762386006545727952126416363772395160160424054510297694526593861721415168598351824673082015204771390692521671399572293585576943475192496285032470650695261461499009341270534507246612036584240902052374014548713606021427447242314154141933695441938760268652970751041515045167335858389078465585588695141793579813120847764798538069660958098703909249634030623109042994759909384286700637882974713389797459956390035371797630094162398443986930933637822572495487962806762351792662732467658377931696668729152229929011140171400799168184468596236898995385030943987026718421897582452269899605844751841721708452698529524482019188434829022022071930952724387801829202155579193632432486563458611062515597898330871955675547349375176848458239825727772960684128800911892927674858131831713591583043878632989897433972689809552502580064242416911837352781)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1377617894613785801479872467228290512959508,1350374033392961541177498565763098982496433,69453588510943374834529233171915111428102913973316688690277518187208253709279002064022634071150672088,146525977127231042538583808618966706179886974875879,1034939118256998090825561175976887441775006274485902007816885591972271199963527821348890065181,170161305948298886334440443097260767518,38483182627592176467145816763133983655967644402755641431219459438693349498198891997254181267677747582823294941487,51628573968791659676919097404200259753459843192630811828992489,573444107586085861766989824570451219734304942360308938969602033646072124932464205970369195620126410521084,8478221253777267383975332680026942332708432119489611243248098352655057698486232095274719831505405,154208703670512698482435357770376559103]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2105067348068909203258202670544644808947661720073593395679634297550036844280060434233740494141126216041365450814262260922542551677356379546016904448453790135510964090393276711613919476460764894073544766847275232524456448092700337074586290164791473859111770403154046928984797285599249071252953244844962245398217782072844504959937593377209952828535313354734342372170628944006582549307711290083281008649528725444267936048543395703064764316222558522188409272124435202997693719841693767476989366485340722642898477841741578542879672727458432381004032139512613880038242330457512110815683678646916259449334232127762324309965394024718548529245656069244281946114843728234890188283835168659034956531408134226575435110881380444847069206066868141674133868148906839549782560472532321442822638072601272761512062774878828072582304919580138843486224460858135725537723435289802813480663808258877800636844360734465339575001541509104915504108789713713640743433512617424708027624523846502023235427157629231331225587467174327163711690504501055514482782717866726283083412492333302071247240790425401832956227808709895895444443427727284378689192501319855536549614768077624509867018517247438644933524577122771437366251762235875779451008669993360597947286349885662535725720802403600458071101298347969356451168018733627972136308751213192320896255011697007492936138521372638839393979519781363811869909412748497499088639829544093489989908541446522300705359833732629213932541707795261644988529286600500569329709344546967879220919379162382048168909284392831920248619961913368542194048493567884781040323926781922353313571284733541829353052176425935882889382872840734419738395585477219255802903162156192557902713452362608829525524612776194300176714629352551052523643745626846036956288839864077103285109462093535456293654100685255615717007687526372744310313326082521012876776107264515040671404467598872316936447943575422747787542383058628600382426569756426558930756564448442478164324028810948815914551843954288091259383545495127840712696304937394409044314106342061717435845917123312574865791337807626834643115272506158301023423853037436399203661497511252275289093196487281503769595532475396456867976171641075266422048208446202064172458445098737554144454412560315024555847823619679135229842563764440156348711792330375409294659149663978045393793487471472537121024259531839951505660889263413042025792168590695722077586347006571181888824324488741514351778125430522074712101953870102583786075735072104347004564888890772502096029412902700394899141633718309334251560759710146673920052191317005961626700490558052884895303388904996386634623647772659648494003815542332694908223169497469315332869016943048096809720010330013143209037840444417687712104566062756223350201651170749655387695813303813135051683263085081231746955012299235865844672746521994477995376564361610462593022273849350109056056649950649602968272533626)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [1075146929833856964441678085903911579853675210463254227456902043367560818482109371978789500111291911617063,1306817890427081417854186471896644575574568,1154371390046500986222594143364054151346729,1165260425787971017053422166830667753077291,72154567911827432642478193432540622279028413644199723375533023148460499455446489280393910788357338685336270781155,126335341539640238089834803865099011610016858412631503707045796320659640377472635780578065,8478221253777267428439494947156361375359690362825767858909224959365834636808006563341969827937204,98208062395217209258566962984841561885889187995296238007395525089771000429480378252151716860082458301034959167954615882455050546799669086165429215411199]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1072218259195363470700735644986711899357298103039749728636126291346183121408837765634314800330016461820577425462682855684280495901011679147443231530660747740219987814242927798386958386936359641609438105123895641313275645448947017975282047469861068562387301151239416393694853381193104601700546295725295083336784605733088961441350917107559899617966156308133878374249813169567792638627975770703408400244817796167250542500576620549564166874344424281724731353468217226065719621160651019365064413981451547257405911506431581978058733451089111296760331132792070842734650302216983385321933981687919007966680489569853667702034141576425144319945105338507592613711542446372369775265719920112226988015896223465629445966483170753392045780733271190059973523574933633511184648864739028172329372551437509332141859681250562462051804389619019515040111400922728079112316433512078559736703005615616420073509681567249769467477205315811093354803458735882660714956650548133192652312157760661857198912146805671760782464429061482291760591000699984040194672339293118674633569706937277480177938346116826968022249085021953142456482841121798949913038490804381561805045993722586104960703798425859570454365853414452573314117101535996042117690681262364753269075181100985717872444832877732196294912775543281257377347984212768162149988518693513811974619895480994414064262588437120732569977279723035781734762487638620349257418551766475057492627825264700549093167875131540236716802841583000357145071323282710646301769939804168394393777107282142118581220960725038142479193116908574841281960653844536222660558374728127153563954532052832075572325547747375657780505040052667553867482408242660546891957110040534330872162451795976962666457393092494478065627660424009452917720377659841294278255528992533792692031052875072785815637040214468604741641256411491181814437907485374982818742020121093748519737991412019502564319311684834335138675835109143609358594642478561987907085427642028453944859458994107657991025548411537476261752280960678371928129975156099808739876172915598787220961346205056754525462509324343577536807494943882671374008318022871223769879815627681739706954851912859352352334740712980040446801690483127120273228447692490084588743201151095044928637363941861035127008837605507341106961394379808237956084297622188097722554361241606472162404581382898353326428368778538487912031120117585836809712357446345336643200742112567209639446316818726415237131847856698161319442076993440780367137714609359172868167315211734707603794943190123177401743871442107001309689430065749416743621686380842693776121925792813014434379042020717239082914586165556594119549299523449235476256600996617456991547686222567944867781626227699478266209661603281729826908250882657166448910513791476378088779227204516406713703041021394616704817906465464554274415412624404138349289185180705908)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [15421794621538115001200537581188844190675886036698181604863988805870349353828774690152,28640545140307069604022170619493739,1786179843303396051188526189910644763317552980249075297410283947875779531896307121,35421207493800379334074,5051706990868387279947214728715030454672799073764658167232,1121655762267805949010340753072830098881986,568963797081595160227451683540440609834559059661625844077954644759806726926599885939332440924694702570948,15421794621535464380120771518809199383881046929248405182568629334976396075491934715333,329669071140176703842412333810634571206,50422389488792764209391633160344457275874742755385017603571143,86237874556518522852129125224779532046080255049161,980097632852458198052313899338989474692557,706460305043346082346817011255782284507594742714449377,2562387610757255303804187217226484010157581397079272268689772126109333265172310227002752544679821837371333379948741246434,2562387610756998378196845184763347326307946222359147746713599671108174379276507569473305284334739639691862372147177569785,6204263375506927920083743500337184641170949093554137972220,5910009275019322134665548896604023470338686587469407567359]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 28819029428992472504955541996495162350910784197847659359778803015815000232420726246860986832698355111887452776741737778537321820432313429012082782472216004727488139391141981797388490969160025631657041621378991127048531512472420889633445897239385433102261527443155860671041128034349192422814129141659637640526525005807636416795731984502853071870180311671790792301707875150549377552837933422587613465956852204077975314516377526623730817190333039572214550171530894615790637024411121374544074485912992934984295894842342573859756112752709067534764778162081422731554774983575697881251205554933615402693080893480418658055639861510797002939318298766176656517553295908560594987551261712815922259474030781791327355988801823240736253677198781590479303234971713697427228662797281477496790624042446301590050982168969199794987058580361921923650778825689736549982381513829244423101617398569972737892541478369897708476117939979457046857697542303648400237981033120279422766791420755346299643836833621272207856045768003742984099000512214981593664004022351321285679031443356118328538710475940911784269784767186425548944312071541737162441574522150580922169680761772155443549469098760766111034931418508140681623042330737347830341758700491571861397280518426535413413732123541525172160031285156010787588989095309473071654750620471729425460598102633471139071867390411742894780603446760245196163940355010405862895286263062788119706813046828513316144603152413152429647054395567905006628749512654335113839494572597708425278479571561214356463965645542205490553092856541190117058790647213333503391885325686444175919700766318477115657983423381049089709743469792245605684789995368812945527950062844682203397871763432210552435799441197588551517301948864453255850051020704639233273264560748833480773314332155137753210728011507593652522821540128041741623645415913990660794957488454751005793631469104134681661443373964375514493748744210564384597520978674572381638908658682787053686186488914010045619743704669483238090944572217145352519684463354339282635073897266012703916813252896815501865341569226677613193743420341238223625628898754723374016919307028095307168918533208821963953114286384834838145184370930459707172981617548280255375275164137576684046204918424307319649364996712378888496403525755540864880581932185849984594860643649477252592662777992202502315268412430708948249181200808453395166767071013457886807685936463948570673535975319218810102628594250616269057844085036130423297211520125724603701995364676632817021885999266974658303927075162245783613118888450586632836899264336042250482859681104984131491629248826677293479422864638540053581753509789766242859539361135862773201249179497034964335886223972380879288759635842782617473765040741518740659209806391819996392887190846766810447752445446071006234833896334670983699319110539533321056718348214650866151160025537564362685332316512392312407074784055758524527254464761)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [69453588510936908903717903831978416200924004332227706312744380726987168810595544250854886144416530088,41216391921710319635653171937394345,3666997061890962855677743837467857206550857895137753389685204697857718,19148773677288656260898231025254085,694489876150646739448540344753430818466101653007875787,568964071288992005166410987909068495562471932999499018553761914829655791821652020873798570657480047705806,28640664053881006709114586780417746,568964344695332603041869476797845158107545106102812833352665840181242671636450042221333021244376735661970,568964344695332605530064092146718582424134722274829307316618518020118016561662714390046353162785242857458,568963797081550330017252116382011877092887828153765510311817100581567364902170610003814520641020898689020,303081428020921273522829887495226376189,50359886647331628080522386625936690825263491067962387752761779174215565311]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 22175533207460402107430068319970862264442559227903257701186619056925341909571760096111558855580728015763565326914063387020736876896973395650790944480697633419369629256447158914149054638644323400025936859544724681504949539292477704152185163429312393233837620026458551138620946368765827300285948634573254749020080686662328882563197837971550353100316433015845640543044807890784900061106065426002138890057956053526981399017157967132841481365241376697399396005905113720409607070162767147492232259466413990987420943478058313461390894602518993277807950761043589779560797719503913473403974983465545705256160705647015003080824055675418977730421020299255356582625267953634494695690436969194001501851282961130480045816276292813402839886904800293198952637702668302796436029410610744561380617406120867047190246151087986700569267802056590900500047044741805881198860856924879187120044656333237519173327084132155811831826103808551967049233638985267467623765208526543497788987010400326685350009392988607415422296393992108475751687908312282302033322595001500454290631098085727366615820998629932940809555579362598392565589981969310998956160980119982606724273195160004905378409803569670271432108689290493242252541720131675892622886001182211104989734864105425677096962019059853892916029501099933739720565070278607974884514047209389043604837098425532636696021906600020466342228446739382238857318395432072651735442890719058094598363752300304515195005407591535389246916311165498844644958784162383403690011346890519220858138045490465446648754318542828794186049833492851431980630844778599691395617187668538236329748541297199622647902992572709737602545088332821686693611811898718847479042092305610745042583762407626742309909965962217757629788635784321494819400566256836483389923274874095478750304712557847351858694351422692642777370369840270864885757837415029604742316538994808513016265437888499909159734285072058179342267469096871771048588608271829722658849429255809479821327725206414517061721490298788639718704963422384143373157178070225502655447920817376160771583660379589770414314343040316778871830594482655964014179128402134117001611907862822757867854891517882197122891326255131595393348782810270915208164362377490100182099537940011232149399619541805908632115314585920037768244192304583577493531922642326398985930382644902676944604525541361937298425532611169418512120808341721913320990301865128970689151590456682609981596801171009450230030073538548665836791848430529590459178529130398595425525445348262767514187726346072609769477686736404184556213252093701518798566344326937192749542762561214617912225799114939507505582328220540787294332555607073653340311911628604083648109539010581227834835897516618141811551921575517033576791048093295981860630513559258999023005212844045235988841130314637992906459081604798818689300540536332770788521226356040349996867003093463160113582884465503909304925429476)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [40242687682541997445961574196559982,3486190284213278512113425334388,4753961791635416667837070065782,22433420678802275156091,27720015251562335917828260075712133664364003597052237136003054566459424893,2060145019929749903983484878974,3486192702064917745769821257859,19554471407518985271453898510123143,232140618563834793207382154,34401353679211550028561421966033039,3486192702064917745756935864464,28558900523671824005096066573975733,41621425985500549017373411233087670,14553057721678265773584816880678148673557070923016394379529144363575483640020192985631911437779136,4268621585320197452985866502338,38944613459446990122823533520863432,37930847710032398237897,26936109651122743585088175274868938,28485177951590149636302,33208120983173028495574,35569592367023072592087,3486192698522926706437427052766,40242836246231619959596417774174431,18256228812486867714883781174870241,37930559479656246526178,34978143527394735669475,33208120787447073849572,30506001937267399695828636403515621,30506001937267399876005604162715878,15239491525480088904936990578494819587112420042379627161234565766673429840899730424039,1034939117892554950262369159440713633862420192222492987262632732284702298425834610531615490280,4575717769086439512511479333111,1366734840804053956537292051786639048032505,4575714142751846661379519201530,3486192702655213575921348296956,337644682454299560315707180920108335368,3005518764696669303458845960068294565806345,37930847780401142415626,24621389435348732077344247130502953082060128523,329668097495384045733648566969608814860,40242687682544653741017831586775309,1053678749320159694678235250336794163640792246964044046,2535534551181956405069248839952,20771099040865030415040840741798161,2535534550148938741340634202386,1911609143276356205338893598996,2535534549853646707775576326421,1911600680795654940527782641947,181245115454917081856229486164069370977974768746780,20771415959560306866274713054331165,20771099040863849787360533543502111,19554471383340321161084746806706464,28558890620151509451813686522528036,28558900523671823842946676698169638,28558900526089675482175947128750375,1257825668947667377452688720169,1860242450111563765013571179436369387406136575663611912157424442189467252995244337,27894738026043368128818,36159455849409736720691,5120268714971372010766963163444,431060048281340003435027335067329630413488736492962111,1030068882744613087672879595842,5070913132336810586925625688387,36159744079785888432452,36159996281365021180229,33208120996367168028999,10385792121615684064395337308684619,41216243335055682440810580035617100,337644682533533763769576553964515213645,14036685339096487350910137165005134,2765985239882804286623818176166197327413583,1030072509817219931297756234064,19554154459810226911145476886217042,114988526218650262012145631227605008723,2386981745434548960166161269077,1198443233426012505543415480662,14036685310082267680159035093008727,2765985239314817513388170656539887715074392,114988526218650261864391506063652405594,329668097495405808612064971131521188187,40242687674078631228906051688055132,26064068012975758010290780044773834694901962428210755759445822516396409181,41216391873348564340362195088556382,10304662483201372620683320763203935,337644682454305604944805254065981866336,12457177434907264756882493581137387314425349610856776319330,10304583255039596262130870181806435,1238076657496294537207491445092,329668097247779110258766661598231249253,329669314529113710393245820771149398375,63216725932636101567584892341092669060983808377194,40242836246231324289216501672100203,10385831774387733035052035771842924,10036277337309508370996634897422416371295469934,2060145019929515718971820097906,2386957563523289040529119527283,2060141394480546692171391582580,22124647872707852085668490796939702167270867317,16877015030530797631132329203745142,2050240292608198564244928086391,16795825970994305773653678373749112,16877015028112355696090513125425530,1426202437480633859230027497851,19554293098212818487381336563138940,1990816752280565271432715059581,138256507110296420813852592492287377790,22123651519956468374645834919676395627987091839,1426200023318937977042495979904,16876708003262297532086269615030657,18256218884788332547777317101388162,19553986086660648848836117639217541,1030072509522072030516449919367,307732021847951258770801432910556152200,18256080241548266697495104807616905,34401353679209041055179220847968650,16876698115458018921932099970154891,20771574415885778080750279213040013,1733325222779563420268831981966,8631736308218206621407411385978191301826280223108202250645,137589296963945678292454703388491792790,20771574432812362868853365308768664,17769450954189063544805585582670234,2535592581244467261746941903261,86969473086653667029468894638366905088780138463651,27720770238683165123916733116202540467643831252158301221844274234469237247]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 139832036197561324549874546766082270050413528717568031586278777274580154395347619742488635695819599455165824920579622347747745286217404345700797561288941081032485690654005175319860317386051490965572773049143940326929675611548749613184358199821791178953314300723197832670764027177921917728449109990561251718877645616327095206420389837858282365000435331767397725746109753078186626708502361373301542294148223384071796344915129186402631256348551667173690037893202698873521283366167733684331583323824975738586170329984413360053910751281925910281557162699433303388749884218809043706533665814480725921355579052422635740311234964669461607667313314898777405347128932360827178416436398388602714695391952240429261969808069223478106628962223915685461802552073887683451096666578159100157782507782008496073705457519426605008958772881591262904483317954186965826825608539534505657994301008706870908125374261695739200373409583886656572994417272003123341248073922482280667079032174610679640229518436716331514215427387916276523063476466007259039726090837163213436011588472941395341609262196534969739652110583772663396501724812395200228983667220529065593104462407983789873549668608826997172054879863726227400678429024949321923789633500630282683095616368743906270755790469230308876551302096505055729377632146377766150972741107970966380574693056836917163692586658533263958412974369640871361155495473359115241598150719035536591503448333042799940676526261821571012052769835484525940714700626195940021853107722299402392070266149171169518800949954968343451843136906509301639994036035324009001603295825685622800220242442038369647134938630218573464202605034669404258114163562852160542825274421816958660928222152468280023588755258098844289234793085710716928000369905214372253116598751709509213053383271662555050469192416688959300183494559789387963747836967818769325600841086568268618215139294687369861026140276986398733497454037581551618407642325363029729283985372260107178296291345474411339765632202433478719798287143980779577281324998062629098052170350453627930430206374941210618643591251730273199500467207179668667036184315976174571788440710472126165595947502405619126840444436500836171833605609853193207238734029518775041036444571793437093275867990705793135085734296495435263690162158896652471900294366508374182535188895380046956302283416992101984178114224696639878810008052520438326163223886078906295480357831809865998538307877857377699975049729306179420939452079495387432251066154704086976290139237216843805308295765927663097311053266515685835029421912114967645013734116448449755348422044809087389055402723133488709062911846357751234460164417501207335171332941256182270710163825833691590419091256357922491699794924269589491981575920939031407174587760830923181433454771020269847768809927389242773047944471001437051065744001950546568686000702111205255409696259326677316579063471988747496497109427099528239295630976496370781870524622394302193433874723388674385529225059123185283616004407644147092856689337519730327583747346788673719656307893129999285939640339967273810451873988576051199951111822414638403002781471031450475197738645473846365677541078212189849760640207828243130888837046056037633745364759926080800432516464453633282686009100219350185110232065235748055759713189555013009944218827373714523307139655782356009816238929074976275386165622619837303339093841898573522917293359760486799716020064550723587580952103652367089073970724260698435397906008111650617767310265461107359171202498668691376792783629665968401298233690265802895187763081417174753061894004603241405704796301501804253039699429817169731863105063069413271203979714604443859757704719241537071866930941967686443572694236313819959502847152063634383329885000)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [22717804179437491446957286592463362,3383883085776753405507118243488631818357200292646012991468759427432968,2535592586705838500459817058825,2387036154918914060811007279626,2535592586705838553236375192075,2535592586410618535487403049484,20771574463039050188133225646899728,2535592582129947014878112367121,2535592585377168447026770854418,20771574467874753916951730047271443,2387020433717107794705136599573,18912425885119998972566907250276540639133418007,20771574470294228869703456376078873,19554293119973778622510648705794587,2387028899739619906485035319836,20771574454573913101669821623943710,149554945094280082065559848312059216448,33207904513509890310725,19554540746666966706270988730483271,908428601441559380768615025889238246304030544741982873116790604372,35569520300618982998650,1034939119167727885580119550270169211168171177258033249102681925036524981299928990659297526621,49820989252580497736329635119573114439554843676766380279579639,8478221264222026838672339355813226177889658326003445002309453483237959499838560689070977023329273,231610794210468466692853724897932714811373515626022691282152308218374635701247]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 377343730321865686311922427674966612478147662219787813572371900182124608109657144631616861596451612369364722149681786079730646273166770556565204690345543467990163980887152168162601515806142798615153588599878677216715073331292731289160699703922379476844585780969866503600995862471047269379695704802526785341522551497012375183866366133958646332282663397289323441503723765306992324331362387066204193818227953272315682465858346352161923851168453373907442386809240521742589913959660900014744308676951812638033613985658047275782442817610814065303388577733477888059571266886048272334553040969951387506869044826585215424203654641526548361620859887171080397111749490771343051388189506376851855171293951831740164725309098257927169734247083462592701568616632546294679997445645329368609589461489325999329747032587245725444419508946561406973357916971324215365652172400391093330405024693041920349212919541554010520957511540638890910960478990665096730741079315186660336783932450139270686061449278034901252116855502613342885102762452398467604586143482742084349254042632314345474543720944555429732312108936826404130000375496305454760744827790435142914990517628628926402665061079429843681774910197897220370450758201764409439402122052102012383024328622692904379039744412839135555029551276419375189784784058023964011914815228420091199320887499533515411637519312368410583014653211111204569084832178158122437901798541265032711846311877286276597806048385650418881629700989333270628493352153603619486719306222945772299287688735207213893857332708599515015817981727555754733388153754573787975072446363376992908200504942604280245268701321718757254788169185018648716303612622274189707662781530269589574142435934770324872952527090363177721359242180627203428338775177888994367239186565643605940656164886501358727356499485313864121744242787898900584939387364810084553530908104827300206284586722508725924335489029199387887781223842987207451622752177920068004459734709983188204809778373611071113596447759342550948133300573497863708358185128078876153307437008654483110795914160255125406123587301266767098447346045868796311102145999746625008149108954181948474687138084993361627985470900452955790608588648223346749837119847864699401013571286638002387195262004955540861238047956006720347279762502049913784069466874893087131007983268303430358209103155760012527500588117588746875274046042090324379018610431625619170945650734331742753018008785783764958648094617723363437912573837175479272728309843971544891672788233410773411372377967819729449857118328965226595862161593774440985165999120257578309957468422414760527853623560267659096300650763951429105774890788645090188322409103377137211932676389399262712130950043219801091392272335100505550291756505130516421552679765247490878124514947503878999793396239532179110009967827157004236952593082475531567286212617384908922061627543626478572846802295721585973392243425101927600219226015254275925837408819128817371846543955909107133105669309910089380127815154509495067992450165317408001961137554302518981825495952972082499718267886376593872476171803849678)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1882543290307995027701720613744854581011351818028323903353234588116220265067824355,24989711337899243128920736365397222,34400779250852148744550660891591915,2387020429584964965630153966834,50423566445368149212034852370861397861935551969015455792874911,19554154458600120463872537188222451,229802647553881499904861259272960114748759786985976398660926163826058700375540,10304662483201077382699548303541749,373574734132079364730303943557065944834076444107281121064958576122,30506001937267399659799836968535547,6470894063934334693024442841957075560950574131979287137730749893559807]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 181897123236054323841503895873373574536867684277254832987883321602280550267975064946223170820762410860276128186497957155338838776748588447606970814576490913293691170310745274009910122835386927475857507397930787312404603317707179922766372644040642889719107037748224304692066951544525948834073157310886779410059433608224908918040536257007618298707377943284922150881855695623846470645342366181163925309044213454798493544472313320125091565908072352184728349951401246804234867801849990335641074009158750012217883565879338014236711102113922872567031448918024863558536922613524154228209841676198835428251873622458220948435545922922723777391949246164401370426173235170215438084177992483326048388983759239814368589511158939967810035974812791833386824986210430211725931004735293082543861364487714453560648503654532427342406178166400434813827714736215574936593725129174545783016369127196642965891502501025094911782975193886700311174119133299928681914162939218651791920758438324463633680707488005829771651890253532750221292298129978075059662943585624093556582523016463137209929955742678218900253779946372163758722398261540359092916606775525140005184381902804942735828926694119774002224053420050835191265849616951368541419354770892979287509249570674793941360391101381772445686787244456381717568258917926021333062960841225638073345712450239849308255473579764166049582212275159097193163081283520403597687981273988606970756674332887620716520101208341542653738900656601806480708649767269545774846457348985861926684226017530707577590896428086879706534192655699508311218815311864382540878730464437042097235117605734753007967322330566347446652932167754686766717927549886197069589340090714161776354690287872901495825733897362544890046131359664860607714334952499616714514194961613184550755538290078715459906627543328908918158871891654039784524912931967543609653652290276929732531706969820078701215568933584321587843170261399231743619152549811210622167983392867266444209337223814670857281999759955395482596012840329537882955775097645263249076815862155702491089659869631130835133953106006683227843841378238425394676291637486271610301859119857479986497231964852129653594010770110197830116208994416870619570191065139203202973890120566911464002286399672334168615177586629129206598522291564473643469888639734413162449136778529969760166158619094619631057817277112307993753303146952865455228375235208651633190307910344239459302861473144409409313041890544397162180673671760750253302877936881059698927146922975836576104797619212454205681417681378047685111595397124573786034259305244749434036687724475993989701517868455568356538731612828552625149083053747225886654416713603957895643463023184271069382692837798541199156074705362170535911055778777047765250707695495232100377463238175375634988220543105201071762019526453493746105987802546870972359313827285725136474950326654594176369632667598806536615517052559941595998782410626123197165096056906950833426656970354432915016294776607530358261819214364110279802193402882055879502417527703215674355585103204815867472)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [28052081000228269161514572527591557099527674696524758122549228612836509285]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 102 s27 17920 (Replay.Compact.unpack 102 17920 703421006316689866343960237457123228739572507277319540406339150315891906221505188641352093291515544510754459282438667903981959091332994593582494509220284910319552683814383033031238822427915238675249569798281596060886281230579204548769054254716640326280287586259685434277363574607781738817369873211962836135902526808061144613541980360333751958120802514012088639378132839505968103396329154762736108438588780159551995705292136726162243994603743468552629845088252600499618868993574015366301719232006485374823381677212081696242200875587053992473775910039873848696)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300084518502476879086935503414820555554961442038000690659336 := by
  have h := step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))))) 18021
  rw [show get s28 18021 = 32566525313674753300084518502476879086935503414820555554961442038000690659336 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300084518502476879086935503414820555554961442038000690659336)
    (b1 : f 1 = true)
    (b9 : f 9 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = false)
    (b49 : f 49 = true)
    (b55 : f 55 = true)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = false)
    (b77 : f 77 = true)
    (b84 : f 84 = true)
    (b86 : f 86 = true)
    (b87 : f 87 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300084518502476879086935503414820555554961442038000690659336 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300084518502476879086935503414820555554961442038000690659336 : Nat).testBit z.val → z.val=3 ∨ z.val=19 ∨ z.val=27 ∨ z.val=45 ∨ z.val=46 ∨ z.val=99 ∨ z.val=111 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=152 ∨ z.val=155 ∨ z.val=169 ∨ z.val=173 ∨ z.val=175 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b23,b49,b55,b61,b63,b65,b76,b77,b84,b86,b87,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has j0 j1 j2 j3 j4 j5 j6 j7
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
  have b9 : total t p u 9 = true := by
    have eq : total t p u 9 = true ↔ (∃ i, q i = (fun h : Fin 6 => (8 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 8 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 8 (by decide)]
    exact eq.mpr (j3.mpr trivial)
  have b13 : total t p u 13 = true := by
    exact unit27 (f:=total t p u) (x:=slot 12 0) (portPin (p:=p) (d:=u) (t:=t) hp 12 0 (incl (by decide)) (by decide))
  have b22 : total t p u 22 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 0) (portPin (p:=p) (d:=u) (t:=t) hp 21 0 (incl (by decide)) (by decide))
  have b23 : total t p u 23 = false := by
    have eq : total t p u 23 = true ↔ (∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 22 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 22 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j4.mp (eq.mp z))
  have b49 : total t p u 49 = true := by
    exact unit27 (f:=total t p u) (x:=slot 48 0) (portPin (p:=p) (d:=u) (t:=t) hp 48 0 (incl (by decide)) (by decide))
  have b55 : total t p u 55 = true := by
    have eq : total t p u 55 = true ↔ (∃ i, q i = (fun h : Fin 6 => (54 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 54 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 54 (by decide)]
    exact eq.mpr (j5.mpr trivial)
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
  have b84 : total t p u 84 = true := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact eq.mpr (j7.mpr trivial)
  have b86 : total t p u 86 = true := by
    exact unit27 (f:=total t p u) (x:=slot 21 1) (portPin (p:=p) (d:=u) (t:=t) hp 21 1 (incl (by decide)) (by decide))
  have b87 : total t p u 87 = true := by
    have eq : total t p u 87 = true ↔ (∃ i, q i = (fun h : Fin 6 => (22 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 22 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 22 (by decide)]
    exact eq.mpr (j6.mpr trivial)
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
  exact block27 (total t p u) result b1 b9 b13 b22 b23 b49 b55 b61 b63 b65 b76 b77 b84 b86 b87 b113 b125 b127
