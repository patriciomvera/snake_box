import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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

theorem bLLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 72018481422339) (leaf 72019286745091)) (.fork (leaf 4334095) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 57729259741193) (.fork (leaf 41233498071043) (leaf 42334217707533))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 20, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 4 [12, 20, 36] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 20, 36, 52] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535522664463) (leaf 79716807745551)) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4309265))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 39, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (leaf 46732801155093)) (.fork (leaf 64327134912533) (.fork (leaf 84114854322185) (leaf 693273020434023940974270644232))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 13, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 13, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 26, 42] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 26, 42, 58] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 76] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332286906393) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 70925010083873) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 29140078370853) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4260135) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 86] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 54, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 54, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 95115071037453) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 63225610018867))) (.fork (leaf 99513654485029) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [6, 54, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 57] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)))) (.fork (.fork (leaf 66528305684533) (.fork (leaf 4243765) (leaf 34638307680295))) (.fork (leaf 65425170161715) (.fork (leaf 65425170161703) (leaf 767577834835439090877182820374))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 35738356228151)) (.fork (leaf 66528439902263) (.fork (leaf 35737953558581) (leaf 31339772813353)))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558569)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136297) (leaf 66524279136281))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (leaf 70926620696633) (.fork (leaf 35738221977645) (leaf 68723839311917))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 68723570810925) (leaf 69823350956087)) (.fork (leaf 70927023349823) (.fork (leaf 35738356228129) (leaf 35738222010401)))) (.fork (.fork (leaf 35737953509409) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 46734412161093))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 49, 1] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [35, 49, 1] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [37, 49, 1] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 42] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 55531042086981) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 51132995575877) (leaf 4391237)))) (.fork (.fork (leaf 47834058006599) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (.fork (leaf 48934106505287) (leaf 4391239))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 50] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 38, 42, 50, 2, 98] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 36, 42, 44] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [34, 38, 42, 46] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 35 [33, 39, 43, 51, 3, 99] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 39, 40] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [35, 36, 43, 44] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 44535120453701) (leaf 57730333745221)) (.fork (leaf 48933166948361) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 66527500640329))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 52] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [34, 44, 4] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [34, 40, 44, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 40, 44, 52, 4, 100] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44, 52, 4, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 52, 4, 100] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 4, 100] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40, 44, 52, 100] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [36, 40, 52, 56] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [36, 44, 52, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391241) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4309323)))) (.fork (.fork (leaf 4342091) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [37, 38, 39, 40] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46, 54, 6, 102] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 6, 102] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 43435743043599)))) (.fork (.fork (leaf 52232104534031) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 53332689952847) (leaf 44535523156041))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [38, 40, 46, 48] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 47, 7] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47, 55, 7, 103] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35, 47, 55, 103] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [39, 40, 47, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 62127843434569)))) (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 53331750395977))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 56] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62127843418129)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361))) (.fork (leaf 62128917192721) (.fork (leaf 831958574084535202057401466896) (leaf 831958574674898568059919368264))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 56] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 8] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 48, 8] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 40 [36, 56, 8] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4342097) (leaf 64327672045651)) (.fork (leaf 64327672045637) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661)) (.fork (leaf 66528305946709) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756377456688769843222))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 58] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [46, 34, 58] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 58, 10, 106] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 46, 48] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [42, 44, 58, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35, 59, 11, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 53332287348821) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (leaf 53332287348761) (.fork (leaf 66526426882121) (leaf 48934106505241))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 59, 11, 107] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 11, 107] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 47, 35, 59, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 60] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 60] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [43, 36, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 36] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 48, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 36, 12] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [42, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 60] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 36, 12] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 44 [36, 60, 12] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 69825364418639))) (.fork (leaf 70927023611999) (.fork (leaf 53332690018385) (leaf 53332689952801))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [37, 61, 13] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 62] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 47 [43, 39, 63] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328209031237))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 66527500754985))))) :=
  ⟨⟨⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 19] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [51, 60, 20] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 66527500509225) (leaf 891386950410734484999266664520)) (.fork (leaf 70926621089897) (.fork (leaf 4227433) (leaf 67627146567755))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [50, 36, 20] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 36] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 36, 20] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [60, 36, 20] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 62, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 54 [50, 38, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 68727597867093) (leaf 68727597867061))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 42] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 42] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 69827109511283) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440148023) (leaf 69826975031351))) (.fork (leaf 70927023808631) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 42, 26] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 58 [62, 42, 26] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 51] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 43] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 43, 27] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 59 [63, 43, 27] (by decide))⟩⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 137997233135739) (leaf 137997233119347)))) (.fork (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 70927023841403))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 125] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 125] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (leaf 4391295) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55, 47, 31, 127] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 0 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 0 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 60] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 56] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 62, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 56] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 60, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [63, 48, 32] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 56] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 60, 32] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 48] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 56, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [62, 48, 32] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 74225961426947)))) (.fork (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 48] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 56, 32] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [60, 48, 32] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 64 [56, 48, 32] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 1] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 65 [66, 97, 1] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 65 [66, 67, 69, 73, 81, 97] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 0 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))) (.fork (leaf 83022322917507) (.fork (leaf 109410601984131) (leaf 83022725570691))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 2 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 3 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 4 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 66 [68, 70, 74, 82, 98, 2] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 1 1 2 (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 75] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [68, 65, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 75] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4407687)))) (.fork (.fork (leaf 4473223) (leaf 84122371432583)) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 71, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 75, 99] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 67 [65, 83, 99] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 67 [68, 71, 75, 83, 99, 3] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 2 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 76] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 72, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [67, 76, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (.fork (leaf 970605443289473469417939566600) (leaf 88520954880137)))) (.fork (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 72, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 68 [66, 76, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 68 [72, 76, 100] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 68 [67, 66, 72, 84, 100, 4] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [68, 72, 76, 80] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [70, 65, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 69 [71, 65, 77] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 69 [65, 77, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 66, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 78, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462536780692576485103419406))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [72, 86, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 70 [66, 86, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 70 [78, 86, 102] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 67, 103] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 79, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [72, 87, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 71 [67, 87, 103] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 71 [72, 69, 67, 79, 103, 7] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 79724190703633) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [71, 87, 103, 119] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 6 1 1 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 8] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 72 [68, 80, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [70, 68, 80, 88, 104, 8] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 68, 80, 88, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 80, 88, 104, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 88, 104, 8] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 104, 8] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 8] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 72 [71, 70, 68, 80, 88, 104] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 99516339658901))) (.fork (leaf 99516071190661) (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [72, 80, 104, 112] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 78, 90] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 66, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 74 [76, 90, 106] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 74 [73, 78, 66, 90, 106, 10] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 101716973527189) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) :=
  ⟨⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [74, 76, 90, 92] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [74, 90, 106, 122] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 9 1 3 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 67] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 79, 107] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 67, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 75 [76, 91, 107] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919)) (.fork (leaf 4456855) (.fork (leaf 88520954929301) (leaf 84122774184073)))) (.fork (.fork (leaf 88520954929289) (leaf 119307817394327)) (.fork (leaf 119307280507017) (.fork (leaf 88520954912905) (leaf 101715631349897))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 75 [73, 79, 67, 91, 107, 11] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [75, 76, 91, 92] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 1 1 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 108] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [75, 68, 108] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 68, 92] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 119309428072601) (leaf 119309428007049)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 106115288539289))) (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4538777))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 76 [80, 92, 108] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 76 [68, 92, 108] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [74, 80, 68, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 80, 68, 92, 108, 12] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 68, 92, 108, 12] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 92, 108, 12] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 76 [75, 74, 80, 68, 108, 12] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [76, 80, 92, 96] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 4 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4571545) (leaf 87421577420827)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397517))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 77 [79, 69, 13] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 77 [78, 79, 73, 69, 93, 109] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 1 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 70] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 88521357615255) (leaf 88521357615247)))) (.fork (.fork (leaf 105014166282395) (.fork (leaf 122606352326811) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 78 [77, 80, 110] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 1 2 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 71] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [80, 77, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 71] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 95] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 75, 111] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 79 [77, 71, 111] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 123705863954585) (.fork (leaf 106113677910161) (leaf 123705863954577)))) (.fork (.fork (leaf 88521223381137) (leaf 106113677893785)) (.fork (leaf 123705863938201) (.fork (leaf 106113677893777) (leaf 123705863938193))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [79, 72, 112] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 76, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 96] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 72, 112] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1030033819615609698666218127392) (.fork (leaf 4424097) (leaf 4489633))) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124806046703747))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [78, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 72, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 80 [76, 96, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 80 [72, 96, 112] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 80 [79, 78, 72, 96, 112, 16] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [82, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 81 [85, 65, 113] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059360903) (leaf 105015642808487)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 81 [89, 65, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 66] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 82 [86, 90, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 83 [87, 91, 67] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [83, 87, 91, 95] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 85 [86, 87, 117] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [85, 118, 22] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 94, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [88, 118, 22] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 131403384938639))) (.fork (leaf 131404458745999) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 94, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 70, 22] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [82, 118, 22] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 70, 22] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 86 [70, 118, 22] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 86 [85, 88, 82, 94, 70, 118] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 87 [83, 71, 119] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 87 [95, 71, 119] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 95, 71, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 119, 23] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 1 2 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [87, 86, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 96, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 88 [86, 72, 120] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 133603213615283) (.fork (leaf 133603213631667) (leaf 101717107974323)))) (.fork (.fork (leaf 134702322573461) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 91, 121] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [90, 93, 121] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 89 [91, 93, 121] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 90 [89, 74, 122] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [92, 94, 82, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 82, 74, 122, 26] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 74, 122, 26] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4571573)))) (.fork (.fork (leaf 100617327796375) (leaf 135801968418967)) (.fork (leaf 135802505322647) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 90 [89, 92, 94, 82, 74, 26] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 25 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 83, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 91 [89, 75, 123] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 91 [95, 75, 123] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 95, 83, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4555191) (leaf 106115288719541))) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 106115288719513))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 75, 123, 27] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 91 [92, 89, 95, 83, 75, 27] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 95, 96] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [91, 92, 123, 124] (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 1 4 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 96] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 90, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136902151184567) (leaf 136901614297241)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136901614280857)))) (.fork (.fork (leaf 136902151184537) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 106115557187757) (leaf 106115557138605))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [91, 76, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 96, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 92 [96, 76, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 93 [95, 77, 125] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 93 [89, 77, 125] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [93, 96, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 90, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905906333)))) (.fork (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 105015911309487))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 78] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [96, 86, 126] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 94 [90, 86, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 93, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 87] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 91, 79] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [96, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 95 [93, 91, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105015642808479) (leaf 141300197744825)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 95 [91, 87, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [94, 92, 88, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 92, 88, 80, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 80, 128, 32] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 128, 32] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 31 1 5 (by decide))⟩,⟨(conC h (total t) (fun {_ _} b => beforeF b) 11 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [98, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [101, 113, 65] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 97 [105, 113, 65] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 114] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 102, 66] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 98 [100, 106, 114] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 125908377247941) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 114912724066501) (leaf 4424133)))) (.fork (.fork (leaf 4538821) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 98 [102, 106, 114] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 98 [97, 100, 106, 114, 66, 34] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [98, 100, 102, 104] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 0 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 33 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 107] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 103, 67] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 114912858284231) (leaf 119311441666247)))) (.fork (.fork (leaf 122609976598727) (.fork (leaf 4587975) (leaf 114912455614661))) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 1129071441495734758279226654792))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 115] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 99 [100, 107, 67] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 99 [97, 103, 107, 115, 67, 35] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 103, 104] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [99, 100, 107, 108] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [99, 103, 107, 111] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 68] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 132506789224649) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 104, 108, 116, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 116, 68, 36] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 68, 36] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [100, 104, 116, 120] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 0 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 1 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 3 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4489675))) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 121509793849541))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 35 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 101 [102, 103, 117] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩,⟨⟨(cycle h (total t) (fun {_ _} b => beforeF b) [101, 102, 103, 104] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 2 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 122609439694991) (leaf 131405532717199))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [104, 98, 110, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 110, 118, 70, 38] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 118, 70, 38] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 102 [101, 104, 98, 110, 118, 38] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 111] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 99, 119] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 111, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [101, 119, 71] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839))) (.fork (leaf 4407759) (.fork (leaf 4587983) (leaf 114912858317001))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 103 [99, 119, 71] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 103 [111, 119, 71] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 99, 111, 119, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 111, 119, 71, 39] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 71, 39] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 103 [104, 101, 99, 111, 119, 39] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [103, 104, 119, 120] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 132505178595529)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 132505178595473))) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 120] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 102, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 100, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [103, 120, 72] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 112] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 100, 72] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bLRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 120410953392339))) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669805403740172337234) (leaf 119311441764563))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 112, 72] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [102, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 120] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 112, 72] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [100, 120, 72] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 104 [112, 120, 72] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 109] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 105 [106, 107, 121] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 105 [107, 109, 97, 121, 73, 41] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [105, 106, 107, 108] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4587987) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 4424149) (leaf 4473301))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 1 5 (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [108, 110, 98, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 122, 74, 42] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 106 [105, 108, 110, 98, 122, 42] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4522453) (leaf 4587989)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439)))) (.fork (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574))) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 123710025179351) (leaf 136905775325399))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 41 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 99, 75] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [105, 111, 99, 123, 75, 43] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 111, 99, 123, 75, 43] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 107 [108, 105, 111, 99, 75, 43] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 111, 112] (by decide)),(cycle h (total t) (fun {_ _} b => beforeF b) [107, 108, 123, 124] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4587991) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043081) (leaf 119311441666201))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 42 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 112] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 112, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 124] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 100, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [107, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 100] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 124] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 112, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [106, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 124] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 100, 76] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 108 [112, 124, 76] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 108 [100, 124, 76] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 122610245001371)))) (.fork (.fork (leaf 138003676356763) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 123709890977997) (leaf 139103322218715))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 111, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [110, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 105, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [111, 125, 77] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 109 [105, 101, 77] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 109 [101, 125, 77] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 126] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 121510733455565) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 139103053717661))) (.fork (leaf 1178586625400023222798062420060) (.fork (leaf 141304224555229) (leaf 4440541))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [109, 106, 102] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 102] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 106, 126] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [112, 126, 78] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 102, 126] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 110 [106, 126, 78] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 110 [109, 112, 106, 102, 78, 46] (by decide)),⟨(cycle h (total t) (fun {_ _} b => beforeF b) [110, 112, 126, 128] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 45 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 123710025195735) (leaf 123710025195727)) (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 123710025097375)))) (.fork (.fork (leaf 122610245099727) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))) (.fork (leaf 4489695) (.fork (leaf 4538847) (leaf 4587999))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 107] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 109, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 103] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 107, 79] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 111 [109, 107, 103, 127, 79, 47] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 0 (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 46 1 5 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141302345490653) (leaf 123710025212065)) (.fork (leaf 141302345490593) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))) (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 128] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 80] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 112 [111, 128, 80] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [110, 108, 104, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 104, 128, 80, 48] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 128, 80, 48] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 112 [111, 110, 108, 104, 128, 48] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))) (.fork (.fork (leaf 129208120270947) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 4 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 10 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 47 1 5 (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 113 [115, 117, 49] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 113 [114, 115, 117, 121, 97, 81] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))) (.fork (leaf 4588005) (.fork (leaf 131407277777123) (leaf 135805324288227))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 4 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 122] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 116, 82] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 114 [113, 122, 98] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 49 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 119] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 123] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 115 [116, 113, 83] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 123] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 115 [113, 119, 99] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [115, 120, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 124] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 120, 100] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 116 [114, 124, 100] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 116 [120, 124, 100] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 1208304440598833875863278518376)) (.fork (leaf 141303956250857) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4588009) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 139104127639725))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 124, 100, 84, 52] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(cycle h (total t) (fun {_ _} b => beforeF b) [116, 120, 124, 128] (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 2 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 1 5 (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 125] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 117 [119, 113, 101] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 117 [113, 125, 101] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 120, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [117, 126, 86] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 114, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 126, 86] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [120, 102, 86] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 126, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 118 [126, 102, 86] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 103] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 117, 87] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 103] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 115, 87] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 132507191861423) (leaf 141303419363561)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 119 [120, 103, 87] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128] (by decide))⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [118, 116, 128, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 116, 128, 104, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 104, 88, 56] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 88, 56] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 0 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 2 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451)))) (.fork (.fork (leaf 134706483716307) (.fork (leaf 138005287166179) (leaf 135805995344083))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 136905641320629))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 3 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 9 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 125, 113] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [122, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 125, 113] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 121 [123, 113, 105] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 105] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 121 [125, 113, 89] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 106] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 126, 90] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [121, 106, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 114] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 126, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [124, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 106] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 114, 90] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 122 [126, 106, 90] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 122 [114, 106, 90] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983342708)) (.fork (leaf 4473333) (.fork (leaf 4588021) (leaf 136905775538391)))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 135805995245751) (leaf 1242968575345848894931856703606))))) :=
  ⟨⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 114, 106, 90, 58] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 122 [121, 124, 126, 114, 90, 58] (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 1 5 (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 121, 91] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 115, 91] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [124, 107, 91] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 123 [121, 107, 91] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4456951) (leaf 4522487)) (.fork (leaf 136905775554793) (.fork (leaf 141303956300009) (leaf 136905775456473)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 1 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 58 1 3 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 124 [123, 116, 108] (by decide))⟩⟩⟩,⟨⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [122, 128, 116, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 128, 116, 108, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 108, 92, 60] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 92, 60] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 0 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 1 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 2 (by decide)),⟨(conC h (total t) (fun {_ _} b => beforeF b) 8 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 3 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 4 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 59 1 5 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 109] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 93] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 121, 61] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 139105067163867) (leaf 139105067163835)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))) (.fork (.fork (leaf 138004481663099) (.fork (leaf 138004481400955) (leaf 141304224768245))) (.fork (leaf 139105067245789) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 109] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 93] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 117, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 109, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 125 [126, 93, 61] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 109, 61] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 125 [117, 93, 61] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122] (by decide))⟩⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 110] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261)))) (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224751809))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide))⟩⟩⟩,⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250849) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1267728283084202655529647472768))) (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277207680))))) :=
  ⟨⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide))⟩,⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide))⟩⟩,⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)),⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 4489729) (leaf 4522497)) (.fork (leaf 4555265) (.fork (leaf 4588033) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (leaf 1171471) (.fork (leaf 1204243) (leaf 1220629))))) :=
  ⟨⟨⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide))⟩,⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)),⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),(Wedge.Fifth.gone h fit 1 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 2 (by decide)),⟨(Wedge.Fifth.gone h fit 3 (by decide)),(Wedge.Fifth.gone h fit 5 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 6 (by decide)),⟨(Wedge.Fifth.gone h fit 8 (by decide)),(Wedge.Fifth.gone h fit 9 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 10 (by decide)),(Wedge.Fifth.gone h fit 13 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 15 (by decide)),⟨(Wedge.Fifth.gone h fit 17 (by decide)),(Wedge.Fifth.gone h fit 18 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 27 (by decide)),⟨(Wedge.Fifth.gone h fit 29 (by decide)),(Wedge.Fifth.gone h fit 30 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 31 (by decide)),⟨(Wedge.Fifth.gone h fit 33 (by decide)),(Wedge.Fifth.gone h fit 34 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 35 (by decide)),(Wedge.Fifth.gone h fit 36 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 37 (by decide)),⟨(Wedge.Fifth.gone h fit 38 (by decide)),(Wedge.Fifth.gone h fit 39 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 40 (by decide)),(Wedge.Fifth.gone h fit 43 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 45 (by decide)),⟨(Wedge.Fifth.gone h fit 46 (by decide)),(Wedge.Fifth.gone h fit 47 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1974385) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 99515533533201))))) :=
  ⟨⟨⟨(Wedge.Fifth.gone h fit 49 (by decide)),(Wedge.Fifth.gone h fit 51 (by decide))⟩,⟨(Wedge.Fifth.gone h fit 53 (by decide)),⟨(Wedge.Fifth.gone h fit 55 (by decide)),(Wedge.Fifth.gone h fit 57 (by decide))⟩⟩⟩,⟨⟨(Wedge.Fifth.gone h fit 58 (by decide)),⟨(Wedge.Fifth.gone h fit 59 (by decide)),(Wedge.Fifth.gone h fit 61 (by decide))⟩⟩,⟨(Wedge.Fifth.gone h fit 63 (by decide)),⟨(uniqueC h sub rfl (by decide) 7 11 (by decide)),(uniqueC h sub rfl (by decide) 7 25 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 137998441078801) (leaf 99516070404121)) (.fork (leaf 137998977949721) (.fork (leaf 117110135758901) (leaf 138000856997941)))) (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 138003138699351) (.fork (leaf 9664815120) (leaf 1138707))))) :=
  ⟨⟨⟨(uniqueC h sub rfl (by decide) 7 60 (by decide)),(uniqueC h sub rfl (by decide) 11 25 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 11 60 (by decide)),⟨(uniqueC h sub rfl (by decide) 25 41 (by decide)),(uniqueC h sub rfl (by decide) 25 60 (by decide))⟩⟩⟩,⟨⟨(uniqueC h sub rfl (by decide) 26 60 (by decide)),(uniqueC h sub rfl (by decide) 41 60 (by decide))⟩,⟨(uniqueC h sub rfl (by decide) 42 60 (by decide)),⟨(jointC h 4 1 7 0 (by decide)),(jointC h 4 1 8 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 11275427880) (leaf 12214951990)) (.fork (leaf 12886040640) (.fork (leaf 13422911560) (leaf 14228217940)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 16107266160) (leaf 16644137080))) (.fork (leaf 16912572540) (.fork (leaf 9663832080) (leaf 10939924496))))) :=
  ⟨⟨⟨(jointC h 4 1 19 0 (by decide)),(jointC h 4 1 26 0 (by decide))⟩,⟨(jointC h 4 1 31 0 (by decide)),⟨(jointC h 4 1 35 0 (by decide)),(jointC h 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 4 1 47 0 (by decide)),⟨(jointC h 4 1 55 0 (by decide)),(jointC h 4 1 59 0 (by decide))⟩⟩,⟨(jointC h 4 1 61 0 (by decide)),⟨(jointC h 7 0 8 0 (by decide)),(jointC h 7 0 16 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 92368640737296) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 13087408144)))) (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016))))) :=
  ⟨⟨⟨(jointC h 7 0 19 0 (by decide)),(jointC h 7 0 25 0 (by decide))⟩,⟨(jointC h 7 0 26 0 (by decide)),⟨(jointC h 7 0 31 0 (by decide)),(jointC h 7 0 32 1 (by decide))⟩⟩⟩,⟨⟨(jointC h 7 0 41 0 (by decide)),(jointC h 7 0 47 0 (by decide))⟩,⟨(jointC h 7 0 55 0 (by decide)),⟨(jointC h 7 0 59 0 (by decide)),(jointC h 7 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 11274616851) (.fork (leaf 12080021523) (leaf 12214255635)))) (.fork (.fork (leaf 12885426195) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 13422362643) (.fork (leaf 13690830867) (leaf 13825064979))))) :=
  ⟨⟨⟨(jointC h 8 0 16 0 (by decide)),(jointC h 8 0 16 1 (by decide))⟩,⟨(jointC h 8 0 19 0 (by decide)),⟨(jointC h 8 0 25 0 (by decide)),(jointC h 8 0 26 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 31 0 (by decide)),⟨(jointC h 8 0 32 0 (by decide)),(jointC h 8 0 32 1 (by decide))⟩⟩,⟨(jointC h 8 0 35 0 (by decide)),⟨(jointC h 8 0 37 0 (by decide)),(jointC h 8 0 38 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14227767315) (leaf 14362001427)) (.fork (leaf 15033171987) (.fork (leaf 16107044883) (leaf 16643981331)))) (.fork (.fork (leaf 16912449555) (.fork (leaf 11275624488) (leaf 12080930868))) (.fork (leaf 12215148598) (.fork (leaf 12886237248) (leaf 13423108168))))) :=
  ⟨⟨⟨(jointC h 8 0 41 0 (by decide)),(jointC h 8 0 42 0 (by decide))⟩,⟨(jointC h 8 0 47 0 (by decide)),⟨(jointC h 8 0 55 0 (by decide)),(jointC h 8 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 8 0 61 0 (by decide)),⟨(jointC h 16 1 19 0 (by decide)),(jointC h 16 1 25 0 (by decide))⟩⟩,⟨(jointC h 16 1 26 0 (by decide)),⟨(jointC h 16 1 31 0 (by decide)),(jointC h 16 1 35 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRLRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 14228414548) (leaf 14362632278)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 16644333688) (leaf 16912769148))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 105564391079976))))) :=
  ⟨⟨⟨(jointC h 16 1 41 0 (by decide)),(jointC h 16 1 42 0 (by decide))⟩,⟨(jointC h 16 0 47 0 (by decide)),⟨(jointC h 16 1 47 0 (by decide)),(jointC h 16 0 55 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 16 1 55 0 (by decide)),⟨(jointC h 16 1 59 0 (by decide)),(jointC h 16 1 61 0 (by decide))⟩⟩,⟨(jointC h 19 0 25 0 (by decide)),⟨(jointC h 19 0 26 0 (by decide)),(jointC h 19 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 123156577386536) (leaf 131952670539816)) (.fork (leaf 136350717116456) (.fork (leaf 138549740404776) (leaf 100067638165556))))) :=
  ⟨⟨⟨(jointC h 19 0 32 1 (by decide)),(jointC h 19 0 35 0 (by decide))⟩,⟨(jointC h 19 0 38 0 (by decide)),⟨(jointC h 19 0 41 0 (by decide)),(jointC h 19 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 19 0 47 0 (by decide)),(jointC h 19 0 55 0 (by decide))⟩,⟨(jointC h 19 0 59 0 (by decide)),⟨(jointC h 19 0 61 0 (by decide)),(jointC h 25 0 26 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 105565196386356) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 131953475846196))) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 105565330604086))))) :=
  ⟨⟨⟨(jointC h 25 0 31 0 (by decide)),(jointC h 25 0 32 1 (by decide))⟩,⟨(jointC h 25 0 35 0 (by decide)),⟨(jointC h 25 0 38 0 (by decide)),(jointC h 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 25 0 42 0 (by decide)),⟨(jointC h 25 0 47 0 (by decide)),(jointC h 25 0 55 0 (by decide))⟩⟩,⟨(jointC h 25 0 59 0 (by decide)),⟨(jointC h 25 0 61 0 (by decide)),(jointC h 26 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 123157516910646) (leaf 131953610063926)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 13087801408))))) :=
  ⟨⟨⟨(jointC h 26 0 32 1 (by decide)),(jointC h 26 0 35 0 (by decide))⟩,⟨(jointC h 26 0 38 0 (by decide)),⟨(jointC h 26 0 41 0 (by decide)),(jointC h 26 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 26 0 47 0 (by decide)),(jointC h 26 0 55 0 (by decide))⟩,⟨(jointC h 26 0 59 0 (by decide)),⟨(jointC h 26 0 61 0 (by decide)),(jointC h 31 0 32 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 123158187999296)))) (.fork (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (leaf 13423370312) (.fork (leaf 14228676692) (leaf 14362894422))))) :=
  ⟨⟨⟨(jointC h 31 0 35 0 (by decide)),(jointC h 31 0 38 0 (by decide))⟩,⟨(jointC h 31 0 41 0 (by decide)),⟨(jointC h 31 0 42 0 (by decide)),(jointC h 31 0 47 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 31 0 55 0 (by decide)),⟨(jointC h 31 0 59 0 (by decide)),(jointC h 31 0 61 0 (by decide))⟩⟩,⟨(jointC h 32 1 35 0 (by decide)),⟨(jointC h 32 1 41 0 (by decide)),(jointC h 32 1 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 15033983072) (leaf 16107724912)) (.fork (leaf 16644595832) (.fork (leaf 16913031292) (leaf 113263120072776)))) (.fork (.fork (leaf 116561655005256) (leaf 123158724870216)) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456))))) :=
  ⟨⟨⟨(jointC h 32 1 47 0 (by decide)),(jointC h 32 1 55 0 (by decide))⟩,⟨(jointC h 32 1 59 0 (by decide)),⟨(jointC h 32 1 61 0 (by decide)),(jointC h 35 0 38 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 35 0 41 0 (by decide)),(jointC h 35 0 47 0 (by decide))⟩,⟨(jointC h 35 0 55 0 (by decide)),⟨(jointC h 35 0 59 0 (by decide)),(jointC h 35 0 61 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 116562057658446) (leaf 131955220676686)) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 117661971955796)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 131955623329876) (leaf 136353669906516))) (.fork (leaf 138552693194836) (.fork (leaf 123159664394326) (leaf 131955757547606))))) :=
  ⟨⟨⟨(jointC h 38 0 41 0 (by decide)),(jointC h 38 0 55 0 (by decide))⟩,⟨(jointC h 38 0 59 0 (by decide)),⟨(jointC h 38 0 61 0 (by decide)),(jointC h 41 0 42 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 41 0 47 0 (by decide)),⟨(jointC h 41 0 55 0 (by decide)),(jointC h 41 0 59 0 (by decide))⟩⟩,⟨(jointC h 41 0 61 0 (by decide)),⟨(jointC h 42 0 47 0 (by decide)),(jointC h 42 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 138552827412566) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2891915))) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3530891))))) :=
  ⟨⟨⟨(jointC h 42 0 61 0 (by decide)),(jointC h 47 0 55 0 (by decide))⟩,⟨(jointC h 47 0 59 0 (by decide)),⟨(jointC h 47 0 61 0 (by decide)),(jointC h 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(jointC h 55 0 61 0 (by decide)),⟨(jointC h 59 0 61 0 (by decide)),(endpointC h 4 1 47 0 (by decide))⟩⟩,⟨(endpointC h 4 1 7 1 (by decide)),⟨(endpointC h 4 1 11 1 (by decide)),(endpointC h 4 1 22 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3580043) (leaf 3678347)) (.fork (leaf 3743883) (.fork (leaf 3940491) (leaf 4071563)))) (.fork (.fork (leaf 4137099) (.fork (leaf 4169867) (leaf 19932512272))) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 24764350480))))) :=
  ⟨⟨⟨(endpointC h 4 1 25 1 (by decide)),(endpointC h 4 1 31 1 (by decide))⟩,⟨(endpointC h 4 1 35 1 (by decide)),⟨(endpointC h 4 1 47 1 (by decide)),(endpointC h 4 1 55 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 4 1 59 1 (by decide)),⟨(endpointC h 4 1 61 1 (by decide)),(endpointC h 7 0 19 0 (by decide))⟩⟩,⟨(endpointC h 7 0 25 0 (by decide)),⟨(endpointC h 7 0 31 0 (by decide)),(endpointC h 7 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301221392) (leaf 25703874576)) (.fork (leaf 27448705040) (.fork (leaf 28925100048) (leaf 29327753232)))) (.fork (.fork (leaf 30669930512) (leaf 31475236880)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 34159591440))))) :=
  ⟨⟨⟨(endpointC h 7 0 59 0 (by decide)),(endpointC h 7 0 62 0 (by decide))⟩,⟨(endpointC h 7 0 11 1 (by decide)),⟨(endpointC h 7 0 22 1 (by decide)),(endpointC h 7 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 7 0 35 1 (by decide)),(endpointC h 7 0 41 1 (by decide))⟩,⟨(endpointC h 7 0 47 1 (by decide)),⟨(endpointC h 7 0 55 1 (by decide)),(endpointC h 7 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2236435) (leaf 2301971)) (.fork (leaf 2433043) (.fork (leaf 2531347) (leaf 2547731)))) (.fork (.fork (leaf 2629651) (.fork (leaf 2695187) (leaf 2727955))) (.fork (leaf 2744339) (.fork (leaf 2793491) (leaf 2809875))))) :=
  ⟨⟨⟨(endpointC h 8 0 7 0 (by decide)),(endpointC h 8 0 11 0 (by decide))⟩,⟨(endpointC h 8 0 19 0 (by decide)),⟨(endpointC h 8 0 25 0 (by decide)),(endpointC h 8 0 26 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 31 0 (by decide)),⟨(endpointC h 8 0 35 0 (by decide)),(endpointC h 8 0 37 0 (by decide))⟩⟩,⟨(endpointC h 8 0 38 0 (by decide)),⟨(endpointC h 8 0 41 0 (by decide)),(endpointC h 8 0 42 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2891795) (leaf 3022867)) (.fork (leaf 3088403) (.fork (leaf 3121171) (leaf 3285011)))) (.fork (.fork (leaf 3350547) (leaf 3579923)) (.fork (leaf 3596307) (.fork (leaf 3678227) (leaf 3743763))))) :=
  ⟨⟨⟨(endpointC h 8 0 47 0 (by decide)),(endpointC h 8 0 55 0 (by decide))⟩,⟨(endpointC h 8 0 59 0 (by decide)),⟨(endpointC h 8 0 61 0 (by decide)),(endpointC h 8 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 11 1 (by decide)),(endpointC h 8 0 25 1 (by decide))⟩,⟨(endpointC h 8 0 26 1 (by decide)),⟨(endpointC h 8 0 31 1 (by decide)),(endpointC h 8 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3776531) (leaf 3842067)) (.fork (leaf 3940371) (.fork (leaf 4071443) (leaf 4136979)))) (.fork (.fork (leaf 4169747) (.fork (leaf 2433059) (leaf 2433187))) (.fork (leaf 2629795) (.fork (leaf 2810019) (leaf 2891939))))) :=
  ⟨⟨⟨(endpointC h 8 0 37 1 (by decide)),(endpointC h 8 0 41 1 (by decide))⟩,⟨(endpointC h 8 0 47 1 (by decide)),⟨(endpointC h 8 0 55 1 (by decide)),(endpointC h 8 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 8 0 61 1 (by decide)),⟨(endpointC h 16 0 19 0 (by decide)),(endpointC h 16 1 19 0 (by decide))⟩⟩,⟨(endpointC h 16 1 31 0 (by decide)),⟨(endpointC h 16 1 42 0 (by decide)),(endpointC h 16 1 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3023011) (leaf 3088547)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3514531)))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3842211))))) :=
  ⟨⟨⟨(endpointC h 16 1 55 0 (by decide)),(endpointC h 16 1 59 0 (by decide))⟩,⟨(endpointC h 16 1 7 1 (by decide)),⟨(endpointC h 16 1 11 1 (by decide)),(endpointC h 16 1 21 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 16 1 22 1 (by decide)),(endpointC h 16 1 25 1 (by decide))⟩,⟨(endpointC h 16 1 31 1 (by decide)),⟨(endpointC h 16 1 35 1 (by decide)),(endpointC h 16 1 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 4169891)))) (.fork (.fork (leaf 18322096168) (.fork (leaf 21543321640) (leaf 22348628008))) (.fork (leaf 22482845736) (.fork (leaf 23690805288) (leaf 24764547112))))) :=
  ⟨⟨⟨(endpointC h 16 1 47 1 (by decide)),(endpointC h 16 0 55 1 (by decide))⟩,⟨(endpointC h 16 1 55 1 (by decide)),⟨(endpointC h 16 1 59 1 (by decide)),(endpointC h 16 1 61 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 7 0 (by decide)),⟨(endpointC h 19 0 31 0 (by decide)),(endpointC h 19 0 37 0 (by decide))⟩⟩,⟨(endpointC h 19 0 38 0 (by decide)),⟨(endpointC h 19 0 47 0 (by decide)),(endpointC h 19 0 55 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 25301418024) (leaf 25569853480)) (.fork (leaf 25704071208) (.fork (leaf 26240942120) (leaf 26912030760)))) (.fork (.fork (leaf 27448901672) (.fork (leaf 27717337128) (leaf 28925296680))) (.fork (leaf 29327949864) (.fork (leaf 29462167592) (leaf 30133256232))))) :=
  ⟨⟨⟨(endpointC h 19 0 59 0 (by decide)),(endpointC h 19 0 61 0 (by decide))⟩,⟨(endpointC h 19 0 62 0 (by decide)),⟨(endpointC h 19 0 2 1 (by decide)),(endpointC h 19 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 11 1 (by decide)),⟨(endpointC h 19 0 13 1 (by decide)),(endpointC h 19 0 22 1 (by decide))⟩⟩,⟨(endpointC h 19 0 25 1 (by decide)),⟨(endpointC h 19 0 26 1 (by decide)),(endpointC h 19 0 31 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRLRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 30670127144) (leaf 31072780328)) (.fork (leaf 31475433512) (.fork (leaf 31609651240) (leaf 32280739880)))) (.fork (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 34159788072))) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 21543419956))))) :=
  ⟨⟨⟨(endpointC h 19 0 35 1 (by decide)),(endpointC h 19 0 38 1 (by decide))⟩,⟨(endpointC h 19 0 41 1 (by decide)),⟨(endpointC h 19 0 42 1 (by decide)),(endpointC h 19 0 47 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 19 0 55 1 (by decide)),⟨(endpointC h 19 0 59 1 (by decide)),(endpointC h 19 0 61 1 (by decide))⟩⟩,⟨(endpointC h 25 0 7 0 (by decide)),⟨(endpointC h 25 0 19 0 (by decide)),(endpointC h 25 0 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 22482944052) (leaf 23690903604)) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (leaf 27448999988) (leaf 29462265908)) (.fork (leaf 30670225460) (.fork (leaf 31072878644) (leaf 31475531828))))) :=
  ⟨⟨⟨(endpointC h 25 0 38 0 (by decide)),(endpointC h 25 0 47 0 (by decide))⟩,⟨(endpointC h 25 0 59 0 (by decide)),⟨(endpointC h 25 0 61 0 (by decide)),(endpointC h 25 0 7 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 25 0 11 1 (by decide)),(endpointC h 25 0 26 1 (by decide))⟩,⟨(endpointC h 25 0 35 1 (by decide)),⟨(endpointC h 25 0 38 1 (by decide)),(endpointC h 25 0 41 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 34159886388) (.fork (leaf 19932823606) (leaf 21543436342)))) (.fork (.fork (leaf 22348742710) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (leaf 25301532726) (.fork (leaf 25569968182) (leaf 26912145462))))) :=
  ⟨⟨⟨(endpointC h 25 0 47 1 (by decide)),(endpointC h 25 0 55 1 (by decide))⟩,⟨(endpointC h 25 0 61 1 (by decide)),⟨(endpointC h 26 0 19 0 (by decide)),(endpointC h 26 0 31 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 37 0 (by decide)),⟨(endpointC h 26 0 47 0 (by decide)),(endpointC h 26 0 55 0 (by decide))⟩⟩,⟨(endpointC h 26 0 59 0 (by decide)),⟨(endpointC h 26 0 61 0 (by decide)),(endpointC h 26 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449016374) (leaf 28925411382)) (.fork (leaf 29328064566) (.fork (leaf 30670241846) (leaf 31072895030)))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (.fork (leaf 34159902774) (leaf 18322292800))))) :=
  ⟨⟨⟨(endpointC h 26 0 11 1 (by decide)),(endpointC h 26 0 22 1 (by decide))⟩,⟨(endpointC h 26 0 25 1 (by decide)),⟨(endpointC h 26 0 35 1 (by decide)),(endpointC h 26 0 38 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 26 0 47 1 (by decide)),(endpointC h 26 0 55 1 (by decide))⟩,⟨(endpointC h 26 0 59 1 (by decide)),⟨(endpointC h 26 0 61 1 (by decide)),(endpointC h 31 0 7 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 19932905536) (leaf 20738211904)) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 23691001920)))) (.fork (.fork (leaf 24764743744) (.fork (leaf 25301614656) (leaf 26912227392))) (.fork (leaf 27449098304) (.fork (leaf 29328146496) (leaf 30670323776))))) :=
  ⟨⟨⟨(endpointC h 31 0 19 0 (by decide)),(endpointC h 31 0 25 0 (by decide))⟩,⟨(endpointC h 31 0 37 0 (by decide)),⟨(endpointC h 31 0 38 0 (by decide)),(endpointC h 31 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 55 0 (by decide)),⟨(endpointC h 31 0 59 0 (by decide)),(endpointC h 31 0 7 1 (by decide))⟩⟩,⟨(endpointC h 31 0 11 1 (by decide)),⟨(endpointC h 31 0 25 1 (by decide)),(endpointC h 31 0 35 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 32280936512) (.fork (leaf 33354678336) (leaf 33891549248)))) (.fork (.fork (leaf 34159984704) (leaf 2236611)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2629827))))) :=
  ⟨⟨⟨(endpointC h 31 0 38 1 (by decide)),(endpointC h 31 0 41 1 (by decide))⟩,⟨(endpointC h 31 0 47 1 (by decide)),⟨(endpointC h 31 0 55 1 (by decide)),(endpointC h 31 0 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 31 0 61 1 (by decide)),(endpointC h 32 1 7 0 (by decide))⟩,⟨(endpointC h 32 0 19 0 (by decide)),⟨(endpointC h 32 1 19 0 (by decide)),(endpointC h 32 1 31 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 2728131) (leaf 2891971)) (.fork (leaf 3023043) (.fork (leaf 3137731) (leaf 3350723)))) (.fork (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3678403))) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3793091))))) :=
  ⟨⟨⟨(endpointC h 32 1 37 0 (by decide)),(endpointC h 32 1 47 0 (by decide))⟩,⟨(endpointC h 32 1 55 0 (by decide)),⟨(endpointC h 32 1 62 0 (by decide)),(endpointC h 32 1 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 22 1 (by decide)),⟨(endpointC h 32 1 25 1 (by decide)),(endpointC h 32 1 31 1 (by decide))⟩⟩,⟨(endpointC h 32 1 35 1 (by decide)),⟨(endpointC h 32 1 37 1 (by decide)),(endpointC h 32 1 38 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 3858627) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137155)))) (.fork (.fork (leaf 4169923) (.fork (leaf 23691067464) (leaf 25301680200))) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 34160050248))))) :=
  ⟨⟨⟨(endpointC h 32 1 42 1 (by decide)),(endpointC h 32 1 47 1 (by decide))⟩,⟨(endpointC h 32 0 55 1 (by decide)),⟨(endpointC h 32 1 55 1 (by decide)),(endpointC h 32 1 59 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 32 1 61 1 (by decide)),⟨(endpointC h 35 0 47 0 (by decide)),(endpointC h 35 0 59 0 (by decide))⟩⟩,⟨(endpointC h 35 0 47 1 (by decide)),⟨(endpointC h 35 0 55 1 (by decide)),(endpointC h 35 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRLRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322407502) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 23691116622) (leaf 25301729358)))) (.fork (.fork (leaf 30133567566) (.fork (leaf 33354793038) (leaf 19933069396))) (.fork (leaf 21543682132) (.fork (leaf 22348988500) (leaf 23691165780))))) :=
  ⟨⟨⟨(endpointC h 38 0 7 0 (by decide)),(endpointC h 38 0 31 0 (by decide))⟩,⟨(endpointC h 38 0 35 0 (by decide)),⟨(endpointC h 38 0 47 0 (by decide)),(endpointC h 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 38 0 31 1 (by decide)),⟨(endpointC h 38 0 55 1 (by decide)),(endpointC h 41 0 19 0 (by decide))⟩⟩,⟨(endpointC h 41 0 31 0 (by decide)),⟨(endpointC h 41 0 37 0 (by decide)),(endpointC h 41 0 47 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 24764907604) (leaf 25301778516)) (.fork (leaf 26912391252) (.fork (leaf 27449262164) (leaf 29328310356)))) (.fork (.fork (leaf 29462528084) (leaf 30133616724)) (.fork (leaf 32281100372) (.fork (leaf 33354842196) (leaf 33891713108))))) :=
  ⟨⟨⟨(endpointC h 41 0 55 0 (by decide)),(endpointC h 41 0 59 0 (by decide))⟩,⟨(endpointC h 41 0 7 1 (by decide)),⟨(endpointC h 41 0 11 1 (by decide)),(endpointC h 41 0 25 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 41 0 26 1 (by decide)),(endpointC h 41 0 31 1 (by decide))⟩,⟨(endpointC h 41 0 47 1 (by decide)),⟨(endpointC h 41 0 55 1 (by decide)),(endpointC h 41 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 34160148564) (leaf 19933085782)) (.fork (leaf 20738392150) (.fork (leaf 21543698518) (leaf 23691182166)))) (.fork (.fork (leaf 26912407638) (.fork (leaf 27449278550) (leaf 29328326742))) (.fork (leaf 33354858582) (.fork (leaf 33891729494) (leaf 34160164950))))) :=
  ⟨⟨⟨(endpointC h 41 0 61 1 (by decide)),(endpointC h 42 0 19 0 (by decide))⟩,⟨(endpointC h 42 0 25 0 (by decide)),⟨(endpointC h 42 0 31 0 (by decide)),(endpointC h 42 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 42 0 7 1 (by decide)),⟨(endpointC h 42 0 11 1 (by decide)),(endpointC h 42 0 25 1 (by decide))⟩⟩,⟨(endpointC h 42 0 55 1 (by decide)),⟨(endpointC h 42 0 59 1 (by decide)),(endpointC h 42 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 18322554976) (leaf 21543780448)) (.fork (leaf 22349086816) (.fork (leaf 24765005920) (leaf 27449360480)))) (.fork (.fork (leaf 29328408672) (leaf 31475892320)) (.fork (leaf 33891811424) (.fork (leaf 34160246880) (leaf 19933298800))))) :=
  ⟨⟨⟨(endpointC h 47 0 7 0 (by decide)),(endpointC h 47 0 31 0 (by decide))⟩,⟨(endpointC h 47 0 37 0 (by decide)),⟨(endpointC h 47 0 55 0 (by decide)),(endpointC h 47 0 11 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 47 0 25 1 (by decide)),(endpointC h 47 0 41 1 (by decide))⟩,⟨(endpointC h 47 0 59 1 (by decide)),⟨(endpointC h 47 0 61 1 (by decide)),(endpointC h 55 0 19 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRLRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22349217904) (.fork (leaf 23691395184) (leaf 25302007920)))) (.fork (.fork (leaf 27449491568) (.fork (leaf 30670717040) (leaf 31476023408))) (.fork (leaf 32281329776) (.fork (leaf 33891942512) (leaf 34160377968))))) :=
  ⟨⟨⟨(endpointC h 55 0 25 0 (by decide)),(endpointC h 55 0 31 0 (by decide))⟩,⟨(endpointC h 55 0 37 0 (by decide)),⟨(endpointC h 55 0 47 0 (by decide)),(endpointC h 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 55 0 11 1 (by decide)),⟨(endpointC h 55 0 35 1 (by decide)),(endpointC h 55 0 41 1 (by decide))⟩⟩,⟨(endpointC h 55 0 47 1 (by decide)),⟨(endpointC h 55 0 59 1 (by decide)),(endpointC h 55 0 61 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 20738670712) (leaf 21543977080)) (.fork (leaf 22349283448) (.fork (leaf 23691460728) (leaf 24765202552)))) (.fork (.fork (leaf 25704726648) (leaf 26241597560)) (.fork (leaf 26912686200) (.fork (leaf 27449557112) (leaf 27717992568))))) :=
  ⟨⟨⟨(endpointC h 59 0 25 0 (by decide)),(endpointC h 59 0 31 0 (by decide))⟩,⟨(endpointC h 59 0 37 0 (by decide)),⟨(endpointC h 59 0 47 0 (by decide)),(endpointC h 59 0 55 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 62 0 (by decide)),(endpointC h 59 0 2 1 (by decide))⟩,⟨(endpointC h 59 0 7 1 (by decide)),⟨(endpointC h 59 0 11 1 (by decide)),(endpointC h 59 0 13 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRLR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 29328605304) (leaf 29462823032)) (.fork (leaf 30670782584) (.fork (leaf 31073435768) (leaf 31476088952)))) (.fork (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20738703484))))) :=
  ⟨⟨⟨(endpointC h 59 0 25 1 (by decide)),(endpointC h 59 0 26 1 (by decide))⟩,⟨(endpointC h 59 0 35 1 (by decide)),⟨(endpointC h 59 0 38 1 (by decide)),(endpointC h 59 0 41 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 59 0 47 1 (by decide)),⟨(endpointC h 59 0 55 1 (by decide)),(endpointC h 59 0 61 1 (by decide))⟩⟩,⟨(endpointC h 61 0 7 0 (by decide)),⟨(endpointC h 61 0 19 0 (by decide)),(endpointC h 61 0 25 0 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRL {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22483533948) (.fork (leaf 23020404860) (leaf 23691493500)))) (.fork (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 25704759420))) (.fork (leaf 26107412604) (.fork (leaf 26241630332) (leaf 26912718972))))) :=
  ⟨⟨⟨(endpointC h 61 0 31 0 (by decide)),(endpointC h 61 0 35 0 (by decide))⟩,⟨(endpointC h 61 0 38 0 (by decide)),⟨(endpointC h 61 0 42 0 (by decide)),(endpointC h 61 0 47 0 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 55 0 (by decide)),⟨(endpointC h 61 0 59 0 (by decide)),(endpointC h 61 0 62 0 (by decide))⟩⟩,⟨(endpointC h 61 0 1 1 (by decide)),⟨(endpointC h 61 0 2 1 (by decide)),(endpointC h 61 0 7 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem bRRRRRRR {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (.fork (.fork (.fork (leaf 27449589884) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))) :=
  ⟨⟨⟨(endpointC h 61 0 11 1 (by decide)),(endpointC h 61 0 22 1 (by decide))⟩,⟨(endpointC h 61 0 25 1 (by decide)),⟨(endpointC h 61 0 26 1 (by decide)),(endpointC h 61 0 31 1 (by decide))⟩⟩⟩,⟨⟨(endpointC h 61 0 35 1 (by decide)),⟨(endpointC h 61 0 38 1 (by decide)),(endpointC h 61 0 41 1 (by decide))⟩⟩,⟨(endpointC h 61 0 47 1 (by decide)),⟨(endpointC h 61 0 55 1 (by decide)),(endpointC h 61 0 59 1 (by decide))⟩⟩⟩⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 72018481422339) (leaf 72019286745091)) (.fork (leaf 4334095) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 57729259741193) (.fork (leaf 41233498071043) (leaf 42334217707533))))) (.fork (.fork (.fork (leaf 44535522664463) (leaf 79716807745551)) (.fork (leaf 44532435656713) (.fork (leaf 79716807745545) (leaf 673482905652448238364382035976)))) (.fork (.fork (leaf 673482905652448238364382052360) (.fork (leaf 673482905652448238364382052364) (leaf 673482905652448230117843501064))) (.fork (leaf 673482905652376172523805573128) (.fork (leaf 673482904471784551806394269704) (leaf 4309265)))))) (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4374801)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (leaf 46732801155093)) (.fork (leaf 64327134912533) (.fork (leaf 84114854322185) (leaf 693273020434023940974270644232))))) (.fork (.fork (.fork (leaf 53332286906393) (leaf 35736342700049)) (.fork (leaf 53328528744465) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 70925010083873) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 29140078370853) (.fork (leaf 727958917284696619459446849542) (leaf 31339772715047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 732911281978543932467369508872)) (.fork (leaf 732911281978543932467369525256) (.fork (leaf 732911281978507899821858521096) (leaf 732911281978543932467369525284)))) (.fork (.fork (leaf 732911280207620468745741565960) (leaf 66527500378153)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4358441) (leaf 4374825)) (.fork (leaf 95111044505637) (.fork (leaf 95111849844781) (leaf 95111044505613)))) (.fork (.fork (leaf 95115071070253) (.fork (leaf 95111849812005) (leaf 95110776004621))) (.fork (leaf 95115071037477) (.fork (leaf 95111849811981) (leaf 95115071168557)))))) (.fork (.fork (.fork (.fork (leaf 95115071037453) (leaf 35737416605737)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 35737416605713)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62125695672337) (leaf 63225610018867))) (.fork (leaf 99513654485029) (.fork (leaf 762625470141591779518863147028) (leaf 762625470141591777869394378772))))) (.fork (.fork (.fork (leaf 762625470141573763470884896788) (leaf 762625470141591779518863261716)) (.fork (leaf 762625470141591779518863261732) (.fork (leaf 762625468075538427215415115796) (leaf 762606125262424593148619816980)))) (.fork (.fork (leaf 66528305684533) (.fork (leaf 4243765) (leaf 34638307680295))) (.fork (leaf 65425170161715) (.fork (leaf 65425170161703) (leaf 767577834835439090877182820374)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 767577834835439091427274276886) (leaf 35738356228151)) (.fork (leaf 66528439902263) (.fork (leaf 35737953558581) (leaf 31339772813353)))) (.fork (.fork (leaf 66524279136309) (leaf 35737953558569)) (.fork (leaf 66524816023607) (.fork (leaf 66524279136297) (leaf 66524279136281))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 66524816023605)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 66524279021593))) (.fork (leaf 70926620696633) (.fork (leaf 35738221977645) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 68723570810925) (leaf 69823350956087)) (.fork (leaf 70927023349823) (.fork (leaf 35738356228129) (leaf 35738222010401)))) (.fork (.fork (leaf 35737953509409) (leaf 792339658304644127970357018656)) (.fork (leaf 792339658304644129069868646432) (.fork (leaf 792339658304644129070137081888) (leaf 792339658304644129070137147424))))) (.fork (.fork (.fork (leaf 792339658304644129070137147440) (leaf 792339655980340863884071403552)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))) (.fork (.fork (leaf 4374849) (.fork (leaf 4399639) (leaf 54430456635395))) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 46734412161093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 802244386511814693860875452420)) (.fork (leaf 48933972287557) (.fork (leaf 51132995575877) (leaf 4391237)))) (.fork (.fork (leaf 47834058006599) (leaf 807196751205662006868798095366)) (.fork (leaf 44535523123271) (.fork (leaf 48934106505287) (leaf 4391239))))) (.fork (.fork (.fork (leaf 44535120453701) (leaf 57730333745221)) (.fork (leaf 48933166948361) (.fork (leaf 812149115899509319876720754696) (leaf 812149115899509319876720771080)))) (.fork (.fork (leaf 812149115899509316028228730888) (.fork (leaf 812149115899473287231209766920) (leaf 812149115309177476872504115208))) (.fork (leaf 812149115899509319876720771140) (.fork (leaf 62129454063689) (leaf 66527500640329)))))) (.fork (.fork (.fork (.fork (leaf 4391241) (leaf 58829174317131)) (.fork (leaf 817101480593356630685620125706) (.fork (leaf 44535523156043) (leaf 4309323)))) (.fork (.fork (leaf 4342091) (.fork (leaf 822053845287203943693542785036) (leaf 822053845287203942044074016780))) (.fork (leaf 822053845287203943693542834188) (.fork (leaf 822053845287149898848545570828) (leaf 822053844696854088489839919116))))) (.fork (.fork (.fork (leaf 822053845287203943693542834244) (leaf 53332555735117)) (.fork (leaf 4243789) (.fork (leaf 4309325) (leaf 43435743043599)))) (.fork (.fork (leaf 52232104534031) (.fork (leaf 827006209981051255051862458382) (leaf 827006209981051255601953816590))) (.fork (leaf 827006209981051255601953849414) (.fork (leaf 53332689952847) (leaf 44535523156041))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 53331750412365) (leaf 62127843434573)) (.fork (leaf 44535523155985) (.fork (leaf 53331750412361) (leaf 62127843434569)))) (.fork (.fork (leaf 44535523123217) (leaf 62128917192783)) (.fork (leaf 53331750412305) (.fork (leaf 62127843434513) (leaf 53331750395977))))) (.fork (.fork (.fork (leaf 62127843418185) (leaf 44535388905489)) (.fork (leaf 62128917192781) (.fork (leaf 53331750395921) (leaf 62127843418129)))) (.fork (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 62127843385361))) (.fork (leaf 62128917192721) (.fork (leaf 831958574084535202057401466896) (leaf 831958574674898568059919368264)))))) (.fork (.fork (.fork (.fork (leaf 4342097) (leaf 64327672045651)) (.fork (leaf 64327672045637) (.fork (leaf 841863304062539150880236142612) (leaf 841863304062557166928214507540)))) (.fork (.fork (leaf 841863303177095435342177665044) (leaf 53332555800661)) (.fork (leaf 66528305946709) (.fork (leaf 846815668756404478286534066198) (leaf 846815668756377456688769843222))))) (.fork (.fork (.fork (leaf 846815668756404478836625522710) (leaf 846815667870933741150711365654)) (.fork (leaf 846815668756404478836625522758) (.fork (leaf 53332287348821) (leaf 48934106603593)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 53332287348809) (leaf 66526963769431))) (.fork (leaf 53332287348761) (.fork (leaf 66526426882121) (leaf 48934106505241))))))) (.fork (.fork (.fork (.fork (.fork (leaf 53332287332425) (leaf 66526963769429)) (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 67626072629275) (leaf 53332555767885)) (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 69825498701903) (leaf 69825364418639))) (.fork (leaf 70927023611999) (.fork (leaf 53332690018385) (leaf 53332689952801)))))) (.fork (.fork (.fork (.fork (leaf 53332287299617) (leaf 871577492225609515379708264480)) (.fork (leaf 871577492225609516479219892256) (.fork (leaf 871577492225609516479488327712) (leaf 871577492225609516479488393248)))) (.fork (.fork (leaf 871577491081897872010833952800) (.fork (leaf 871577492225609516479488393296) (leaf 4260193))) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4391265)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4391267) (leaf 64328209031237))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 66527500754985)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 62129453998121)))) (.fork (.fork (leaf 66527500509225) (leaf 891386950410734484999266664520)) (.fork (leaf 70926621089897) (.fork (leaf 4227433) (leaf 67627146567755))))) (.fork (.fork (.fork (leaf 59930564993069) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 911196409186092209084383756336) (leaf 911196409186092210183895384112))) (.fork (leaf 911196409186092210184163819568) (.fork (leaf 911196408632676376074215096368) (leaf 911196409186092210184164016176)))))) (.fork (.fork (.fork (.fork (leaf 911196409186092210184164016208) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4334095)))) (.fork (.fork (leaf 4358513) (leaf 68727597867123)) (.fork (leaf 66528306159701) (.fork (leaf 68727597867093) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528305913909) (leaf 68727329169461)) (.fork (leaf 69827109511283) (.fork (leaf 69827109511271) (leaf 69827109511255)))) (.fork (.fork (leaf 69827109511223) (.fork (leaf 66528440148023) (leaf 69826975031351))) (.fork (leaf 70927023808631) (.fork (leaf 931005867666333555936184696888) (leaf 931005867666333557035696324664))))))) (.fork (.fork (.fork (.fork (.fork (leaf 931005867408065628105368862776) (leaf 931005867666333557036501631032)) (.fork (leaf 931005867666333557036501762104) (.fork (leaf 931005867666333557036501762136) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4301323) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4391289) (leaf 69827377979507)) (.fork (leaf 69827377979499) (.fork (leaf 137997233135739) (leaf 137997233119347)))) (.fork (.fork (leaf 137997233119339) (.fork (leaf 137997233119323) (leaf 70927023841403))) (.fork (leaf 940910596906454227163330347068) (.fork (leaf 4243837) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 945862961526514563876414799934) (.fork (leaf 4211071) (leaf 4235779)))) (.fork (.fork (leaf 4391295) (.fork (leaf 70927023841401) (leaf 70927023841393))) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625))))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (leaf 70926889525345) (.fork (leaf 70926889525313) (leaf 70926889394241)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 74225961426947)))) (.fork (.fork (leaf 107211310260227) (leaf 955748349207967563039883952259)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4538755) (leaf 4563499)))) (.fork (.fork (leaf 4571523) (.fork (leaf 960700713901814876047806603268) (leaf 4473221))) (.fork (leaf 83022322917507) (.fork (leaf 109410601984131) (leaf 83022725570691)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 965653078595662189055595044870) (leaf 4407687)))) (.fork (.fork (leaf 4473223) (leaf 84122371432583)) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 110511187435657) (.fork (leaf 970605443289473469417939566600) (leaf 88520954880137)))) (.fork (.fork (leaf 4456841) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 111610833232003) (.fork (leaf 95117487743109) (leaf 95118293082253))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 985462536780692576485103419406))))) (.fork (.fork (.fork (leaf 131405532487823) (leaf 4456847)) (.fork (leaf 79724190703633) (.fork (leaf 88520417943569) (leaf 990414902064898750246514917392)))) (.fork (.fork (leaf 990414902064898750246649135120) (.fork (leaf 990414902064898750246649167888) (leaf 990414902064831194602836918288))) (.fork (leaf 990414901474535384244131266576) (.fork (leaf 990405230067978467210733617168) (leaf 990414902064898750246649168008)))))) (.fork (.fork (.fork (.fork (leaf 123709085196433) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4571537) (leaf 99516339658901))) (.fork (leaf 99516071190661) (.fork (leaf 117110136316053) (leaf 1000319631452557347465475424276))))) (.fork (.fork (.fork (leaf 101716973527189) (leaf 134704470073493)) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4522389)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1005271996146404660473263865878) (leaf 101717107744919)) (.fork (leaf 4456855) (.fork (leaf 88520954929301) (leaf 84122774184073)))) (.fork (.fork (leaf 88520954929289) (leaf 119307817394327)) (.fork (leaf 119307280507017) (.fork (leaf 88520954912905) (leaf 101715631349897))))) (.fork (.fork (.fork (leaf 119309428072601) (leaf 119309428007049)) (.fork (leaf 1010224360840251973481186525208) (.fork (leaf 1010224360840251973481320742936) (leaf 1010224360840220446634527490072)))) (.fork (.fork (leaf 1010224360840251973481320841240) (.fork (leaf 1010224359954776731096469012504) (leaf 106115288539289))) (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4538777)))))) (.fork (.fork (.fork (.fork (leaf 4571545) (leaf 87421577420827)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4571547) (leaf 88521223397517))))) (.fork (.fork (.fork (leaf 121506840682651) (leaf 1020129090227928585098253926428)) (.fork (leaf 4489629) (.fork (leaf 88521357615255) (leaf 88521357615247)))) (.fork (.fork (leaf 105014166282395) (.fork (leaf 122606352326811) (leaf 87421577519247))) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88521357598865) (leaf 106113677910169)) (.fork (leaf 123705863954585) (.fork (leaf 106113677910161) (leaf 123705863954577)))) (.fork (.fork (leaf 88521223381137) (leaf 106113677893785)) (.fork (leaf 123705863938201) (.fork (leaf 106113677893777) (leaf 123705863938193))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123705863905425) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1030033819615609698666218127392) (.fork (leaf 4424097) (leaf 4489633))) (.fork (leaf 4571553) (.fork (leaf 124805644050563) (leaf 124806046703747)))))) (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 100617059360903) (leaf 105015642808487)))) (.fork (.fork (leaf 129204361732267) (.fork (leaf 95119232573485) (leaf 130303739125805))) (.fork (leaf 103915728511021) (.fork (leaf 97318390046765) (leaf 130304007577645))))) (.fork (.fork (.fork (leaf 103915460010029) (leaf 95118829920301)) (.fork (leaf 130303739076653) (.fork (leaf 103915459813421) (leaf 130304812884013)))) (.fork (.fork (leaf 130303738880045) (.fork (leaf 1059748007188411278803332268172) (leaf 131403384938639))) (.fork (leaf 131404458745999) (.fork (leaf 1064700371882249584611865772078) (leaf 1064700371365736244199323451438))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1064700371882249584611865968686) (leaf 1064685864255900868649226977326)) (.fork (leaf 4407727) (.fork (leaf 4489647) (leaf 106114751783085)))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 102816619602099) (leaf 133602945179827)) (.fork (leaf 133603213615283) (.fork (leaf 133603213631667) (leaf 101717107974323)))) (.fork (.fork (leaf 134702322573461) (.fork (leaf 1079557465668652625654730358836) (leaf 1079557465668639113206580805684))) (.fork (leaf 1079557465521065160616904392756) (.fork (leaf 1079557465668652625655669882932) (leaf 1079557465668652625655670014004)))))) (.fork (.fork (.fork (.fork (leaf 1079540540559590555808458506292) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4571573)))) (.fork (.fork (leaf 100617327796375) (leaf 135801968418967)) (.fork (leaf 135802505322647) (.fork (leaf 1084509830362490931463398277174) (leaf 1084509830141125496230477217846))))) (.fork (.fork (.fork (leaf 1084509830362490931464203583542) (leaf 1084509830362490931464203714614)) (.fork (leaf 1084492905179650891422031331382) (.fork (leaf 106115691389111) (leaf 136905775063223)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4555191) (leaf 106115288719541))) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 106115288719513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 136901614297241)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136901614280857)))) (.fork (.fork (leaf 136902151184537) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 106115557187757) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905906333)))) (.fork (.fork (leaf 106115691405495) (.fork (leaf 106115691405487) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 106115691307167) (leaf 105015911309487)))))) (.fork (.fork (.fork (.fork (leaf 105015642808479) (leaf 141300197744825)) (.fork (leaf 1109271653573446052925511303232) (.fork (leaf 1109271653573455060124766044224) (leaf 1109271653573455062323789299776)))) (.fork (.fork (leaf 1109271653573455062324326170688) (.fork (leaf 1109271653573455062324326301760) (leaf 1109252612881106658073752371264))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))) (.fork (.fork (.fork (leaf 4522433) (leaf 4571585)) (.fork (leaf 4596271) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 1119166712108040132263515553860)) (.fork (leaf 1119166712108022117865006071876) (.fork (leaf 114912724066501) (leaf 4424133)))) (.fork (.fork (leaf 4538821) (leaf 4587973)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 1124119076801887445271303995462) (.fork (leaf 114912858284231) (leaf 119311441666247)))) (.fork (.fork (leaf 122609976598727) (.fork (leaf 4587975) (leaf 114912455614661))) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 1129071441495734758279226654792)))))) (.fork (.fork (.fork (.fork (leaf 1129071441495734758279360872520) (leaf 1129071441495703231432567619656)) (.fork (leaf 1129071441200555326253214793800) (.fork (leaf 1129066605497276867736515969096) (leaf 1129071441495734758279361364040)))) (.fork (.fork (leaf 132506789224649) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))))) (.fork (.fork (.fork (leaf 4538825) (leaf 4587977)) (.fork (leaf 120410416455883) (.fork (leaf 129206509478091) (leaf 1134023806189564056888371396682)))) (.fork (.fork (leaf 114912858317003) (.fork (leaf 4407755) (leaf 4489675))) (.fork (leaf 4538827) (.fork (leaf 4587979) (leaf 121509793849541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138976170883411369896294056012) (leaf 1138976170883397857448144502860)) (.fork (leaf 1138976170883411369896696709196) (.fork (leaf 1138976170440675999679115264076) (leaf 1138971334737397541162416439372)))) (.fork (.fork (leaf 1138976170883411369896697167948) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 122609439694991) (leaf 131405532717199))))) (.fork (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 1143928535577249675704961974350) (.fork (leaf 1143928535577249675705230409806) (leaf 1143928535060736335292688089166)))) (.fork (.fork (leaf 1143923699357457876775989264462) (.fork (leaf 1143928535577249675705230868558) (leaf 132507191877839))) (.fork (leaf 4407759) (.fork (leaf 4587983) (leaf 114912858317001)))))) (.fork (.fork (.fork (.fork (leaf 123709085573325) (leaf 132505178595533)) (.fork (leaf 114912858316945) (.fork (leaf 123709085573321) (leaf 132505178595529)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 132506252353743) (leaf 132505178595473))) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 114912724066449))))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 120410953392339))) (.fork (leaf 133605092925651) (.fork (leaf 1153833264669805403740172337234) (leaf 119311441764563))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4587987) (.fork (leaf 1158785629363652716748094996564) (leaf 1158785629216065251710269030484)))) (.fork (.fork (leaf 1158785629363652716749034520660) (leaf 1158778375661147563935220793428)) (.fork (leaf 1158785629363652716749034913876) (.fork (leaf 4424149) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4522453) (leaf 4587989)) (.fork (leaf 135804653068487) (.fork (leaf 122609976533143) (leaf 135804653068439)))) (.fork (.fork (leaf 1163737994057486516208356474966) (.fork (leaf 1163737994057491022556762914902) (leaf 1163737993836125587323841855574))) (.fork (leaf 1163730740281207899548793618518) (.fork (leaf 123710025179351) (leaf 136905775325399)))))) (.fork (.fork (.fork (.fork (leaf 4587991) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 136903762043093) (leaf 119311441764505)))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 136903762043081) (leaf 119311441666201))))) (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122610379350171) (leaf 121510733373595)) (.fork (leaf 138003542139035) (.fork (leaf 122610245066907) (leaf 122610245001371)))) (.fork (.fork (leaf 138003676356763) (leaf 120410684874907)) (.fork (leaf 138003407790235) (.fork (leaf 123709890977997) (leaf 139103322218715))))) (.fork (.fork (.fork (leaf 121510733455565) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717709) (leaf 139103053717661))) (.fork (leaf 1178586625400023222798062420060) (.fork (leaf 141304224555229) (leaf 4440541)))))) (.fork (.fork (.fork (.fork (leaf 123710025195735) (leaf 123710025195727)) (.fork (leaf 123710025162959) (.fork (leaf 123710025162911) (leaf 123710025097375)))) (.fork (.fork (leaf 122610245099727) (.fork (leaf 1183547452574598831010953281630) (leaf 4407775))) (.fork (leaf 4489695) (.fork (leaf 4538847) (leaf 4587999))))) (.fork (.fork (.fork (leaf 141302345490653) (leaf 123710025212065)) (.fork (leaf 141302345490593) (.fork (leaf 1188499817268446144018875940960) (leaf 1188499817268455151218130681952)))) (.fork (.fork (leaf 1188499817268455153417153937504) (.fork (leaf 1188499817268455153417690808416) (leaf 1188490447982663666200514658400))) (.fork (leaf 1188499817268455153417691201632) (.fork (leaf 4424161) (leaf 4456929)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4563499) (leaf 4588001)))) (.fork (.fork (leaf 129208120270947) (leaf 1193447346517305449837751713954)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4588003) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134705544192197) (leaf 1198399711211152762293703704676))) (.fork (leaf 4588005) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 136905372803303)))) (.fork (.fork (leaf 132506789404873) (leaf 136905372803301)) (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 1208304440340565946931072008296) (leaf 1208304440598833875863278518376)) (.fork (leaf 141303956250857) (.fork (leaf 4424169) (leaf 4473321)))) (.fork (.fork (leaf 4588009) (.fork (leaf 138004750229731) (leaf 131407411962059))) (.fork (leaf 138004481728715) (.fork (leaf 132507057873069) (leaf 139104127639725))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (leaf 132507192090831)) (.fork (leaf 132507192090799) (.fork (leaf 132507192058063) (leaf 132507192058031))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 141303419363561)) (.fork (leaf 1228113899115946189564484649072) (.fork (leaf 1228113899115955196763739390064) (leaf 1228113899115955198962762645616)))) (.fork (.fork (leaf 1228109365533442170262822191216) (.fork (leaf 1228113899115955198964373258352) (leaf 1228113899115955198964373520496))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4530727)) (.fork (leaf 4555249) (.fork (leaf 4588017) (leaf 138005152948451)))) (.fork (.fork (leaf 134706483716307) (.fork (leaf 138005287166179) (leaf 135805995344083))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483601589) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1238015001726190974494014079092) (leaf 1238016210762704572061983342708)) (.fork (leaf 4473333) (.fork (leaf 4588021) (leaf 136905775538391)))) (.fork (.fork (leaf 136905775538359) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 135805995245751) (leaf 1242968575345848894931856703606))))) (.fork (.fork (.fork (leaf 4456951) (leaf 4522487)) (.fork (leaf 136905775554793) (.fork (leaf 141303956300009) (leaf 136905775456473)))) (.fork (.fork (leaf 1247920940039696207939779362936) (.fork (leaf 1247920940039705215139034103928) (leaf 1247918824308831417896466317432))) (.fork (leaf 1247920940039705221736103870584) (.fork (leaf 1247920940039705221737177612408) (leaf 1247920940039705221737177874552)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4497955) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4588025)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 139105067229307))))) (.fork (.fork (.fork (leaf 139105067163867) (leaf 139105067163835)) (.fork (leaf 139105067163771) (.fork (leaf 139105067032699) (leaf 139105066770555)))) (.fork (.fork (leaf 138004481663099) (.fork (leaf 138004481400955) (leaf 141304224768245))) (.fork (leaf 139105067245789) (.fork (leaf 1257824460501553204927940493436) (leaf 4424189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 4465183)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261)))) (.fork (.fork (leaf 4588029) (leaf 4432411)) (.fork (leaf 141304224751857) (.fork (leaf 141304224751841) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224686305) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250849) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 1267728283084202655529647472768))) (.fork (leaf 1267728283084220669928156954752) (.fork (leaf 1267728283084220674326203465856) (leaf 1267728283084220674327277207680)))))) (.fork (.fork (.fork (.fork (leaf 4489729) (leaf 4522497)) (.fork (leaf 4555265) (.fork (leaf 4588033) (leaf 1089541)))) (.fork (.fork (leaf 1105927) (.fork (leaf 1122313) (leaf 1155085))) (.fork (leaf 1171471) (.fork (leaf 1204243) (leaf 1220629))))) (.fork (.fork (.fork (leaf 1237015) (leaf 1286173)) (.fork (leaf 1318945) (.fork (leaf 1351717) (leaf 1368103)))) (.fork (.fork (leaf 1515577) (.fork (leaf 1548349) (leaf 1564735))) (.fork (leaf 1581121) (.fork (leaf 1613893) (leaf 1630279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 1663051)) (.fork (leaf 1679437) (.fork (leaf 1695823) (leaf 1712209)))) (.fork (.fork (leaf 1728595) (leaf 1777753)) (.fork (leaf 1810525) (.fork (leaf 1826911) (leaf 1843297))))) (.fork (.fork (.fork (leaf 1876069) (leaf 1908841)) (.fork (leaf 1941613) (.fork (leaf 1974385) (leaf 2007157)))) (.fork (.fork (leaf 2023543) (.fork (leaf 2039929) (leaf 2072701))) (.fork (leaf 2105473) (.fork (leaf 84122370514961) (leaf 99515533533201)))))) (.fork (.fork (.fork (.fork (leaf 137998441078801) (leaf 99516070404121)) (.fork (leaf 137998977949721) (.fork (leaf 117110135758901) (leaf 138000856997941)))) (.fork (.fork (leaf 138000991215671) (leaf 138003004481621)) (.fork (leaf 138003138699351) (.fork (leaf 9664815120) (leaf 1138707))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 12214951990)) (.fork (leaf 12886040640) (.fork (leaf 13422911560) (leaf 14228217940)))) (.fork (.fork (leaf 15033524320) (.fork (leaf 16107266160) (leaf 16644137080))) (.fork (leaf 16912572540) (.fork (leaf 9663832080) (leaf 10939924496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 105562780467216) (leaf 13087408144)))) (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 138548129792016))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 11274616851) (.fork (leaf 12080021523) (leaf 12214255635)))) (.fork (.fork (leaf 12885426195) (.fork (leaf 548883) (leaf 1597459))) (.fork (leaf 13422362643) (.fork (leaf 13690830867) (leaf 13825064979)))))) (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14362001427)) (.fork (leaf 15033171987) (.fork (leaf 16107044883) (leaf 16643981331)))) (.fork (.fork (leaf 16912449555) (.fork (leaf 11275624488) (leaf 12080930868))) (.fork (leaf 12215148598) (.fork (leaf 12886237248) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 14228414548) (leaf 14362632278)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 16644333688) (leaf 16912769148))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 105564391079976)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 123156577386536) (leaf 131952670539816)) (.fork (leaf 136350717116456) (.fork (leaf 138549740404776) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 105565196386356) (leaf 13087703092)) (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 116560312827956)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 131953475846196))) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 105565330604086)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 123157516910646) (leaf 131953610063926)) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 13087801408))))) (.fork (.fork (.fork (leaf 109964048269376) (leaf 113262583201856)) (.fork (leaf 116561118134336) (.fork (leaf 117660629778496) (leaf 123158187999296)))) (.fork (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 138551351017536))) (.fork (leaf 13423370312) (.fork (leaf 14228676692) (leaf 14362894422))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 16107724912)) (.fork (leaf 16644595832) (.fork (leaf 16913031292) (leaf 113263120072776)))) (.fork (.fork (leaf 116561655005256) (leaf 123158724870216)) (.fork (leaf 131954818023496) (.fork (leaf 136352864600136) (leaf 138551887888456))))) (.fork (.fork (.fork (leaf 116562057658446) (leaf 131955220676686)) (.fork (leaf 136353267253326) (.fork (leaf 138552290541646) (leaf 117661971955796)))) (.fork (.fork (leaf 123159530176596) (.fork (leaf 131955623329876) (leaf 136353669906516))) (.fork (leaf 138552693194836) (.fork (leaf 123159664394326) (leaf 131955757547606)))))) (.fork (.fork (.fork (.fork (leaf 138552827412566) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (.fork (leaf 138555109113976) (leaf 2891915))) (.fork (leaf 3285131) (.fork (leaf 3350667) (leaf 3530891))))) (.fork (.fork (.fork (leaf 3580043) (leaf 3678347)) (.fork (leaf 3743883) (.fork (leaf 3940491) (leaf 4071563)))) (.fork (.fork (leaf 4137099) (.fork (leaf 4169867) (leaf 19932512272))) (.fork (leaf 20737818640) (.fork (leaf 21543125008) (leaf 24764350480)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25301221392) (leaf 25703874576)) (.fork (leaf 27448705040) (.fork (leaf 28925100048) (leaf 29327753232)))) (.fork (.fork (leaf 30669930512) (leaf 31475236880)) (.fork (leaf 32280543248) (.fork (leaf 33354285072) (leaf 34159591440))))) (.fork (.fork (.fork (leaf 2236435) (leaf 2301971)) (.fork (leaf 2433043) (.fork (leaf 2531347) (leaf 2547731)))) (.fork (.fork (leaf 2629651) (.fork (leaf 2695187) (leaf 2727955))) (.fork (leaf 2744339) (.fork (leaf 2793491) (leaf 2809875)))))) (.fork (.fork (.fork (.fork (leaf 2891795) (leaf 3022867)) (.fork (leaf 3088403) (.fork (leaf 3121171) (leaf 3285011)))) (.fork (.fork (leaf 3350547) (leaf 3579923)) (.fork (leaf 3596307) (.fork (leaf 3678227) (leaf 3743763))))) (.fork (.fork (.fork (leaf 3776531) (leaf 3842067)) (.fork (leaf 3940371) (.fork (leaf 4071443) (leaf 4136979)))) (.fork (.fork (leaf 4169747) (.fork (leaf 2433059) (leaf 2433187))) (.fork (leaf 2629795) (.fork (leaf 2810019) (leaf 2891939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 3023011) (leaf 3088547)) (.fork (leaf 3285155) (.fork (leaf 3350691) (leaf 3514531)))) (.fork (.fork (leaf 3530915) (leaf 3580067)) (.fork (leaf 3678371) (.fork (leaf 3743907) (leaf 3842211))))) (.fork (.fork (.fork (leaf 3940515) (leaf 4071459)) (.fork (leaf 4071587) (.fork (leaf 4137123) (leaf 4169891)))) (.fork (.fork (leaf 18322096168) (.fork (leaf 21543321640) (leaf 22348628008))) (.fork (leaf 22482845736) (.fork (leaf 23690805288) (leaf 24764547112)))))) (.fork (.fork (.fork (.fork (leaf 25301418024) (leaf 25569853480)) (.fork (leaf 25704071208) (.fork (leaf 26240942120) (leaf 26912030760)))) (.fork (.fork (leaf 27448901672) (.fork (leaf 27717337128) (leaf 28925296680))) (.fork (leaf 29327949864) (.fork (leaf 29462167592) (leaf 30133256232))))) (.fork (.fork (.fork (leaf 30670127144) (leaf 31072780328)) (.fork (leaf 31475433512) (.fork (leaf 31609651240) (leaf 32280739880)))) (.fork (.fork (leaf 33354481704) (.fork (leaf 33891352616) (leaf 34159788072))) (.fork (leaf 18322194484) (.fork (leaf 19932807220) (leaf 21543419956))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 22482944052) (leaf 23690903604)) (.fork (leaf 25301516340) (.fork (leaf 25569951796) (leaf 26912129076)))) (.fork (.fork (leaf 27448999988) (leaf 29462265908)) (.fork (leaf 30670225460) (.fork (leaf 31072878644) (leaf 31475531828))))) (.fork (.fork (.fork (leaf 32280838196) (leaf 33354580020)) (.fork (leaf 34159886388) (.fork (leaf 19932823606) (leaf 21543436342)))) (.fork (.fork (leaf 22348742710) (.fork (leaf 23690919990) (leaf 24764661814))) (.fork (leaf 25301532726) (.fork (leaf 25569968182) (leaf 26912145462)))))) (.fork (.fork (.fork (.fork (leaf 27449016374) (leaf 28925411382)) (.fork (leaf 29328064566) (.fork (leaf 30670241846) (leaf 31072895030)))) (.fork (.fork (leaf 32280854582) (leaf 33354596406)) (.fork (leaf 33891467318) (.fork (leaf 34159902774) (leaf 18322292800))))) (.fork (.fork (.fork (leaf 19932905536) (leaf 20738211904)) (.fork (leaf 22348824640) (.fork (leaf 22483042368) (leaf 23691001920)))) (.fork (.fork (leaf 24764743744) (.fork (leaf 25301614656) (leaf 26912227392))) (.fork (leaf 27449098304) (.fork (leaf 29328146496) (leaf 30670323776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 31072976960) (leaf 31475630144)) (.fork (leaf 32280936512) (.fork (leaf 33354678336) (leaf 33891549248)))) (.fork (.fork (leaf 34159984704) (leaf 2236611)) (.fork (leaf 2433091) (.fork (leaf 2433219) (leaf 2629827))))) (.fork (.fork (.fork (leaf 2728131) (leaf 2891971)) (.fork (leaf 3023043) (.fork (leaf 3137731) (leaf 3350723)))) (.fork (.fork (leaf 3530947) (.fork (leaf 3580099) (leaf 3678403))) (.fork (leaf 3743939) (.fork (leaf 3776707) (leaf 3793091)))))) (.fork (.fork (.fork (.fork (leaf 3858627) (leaf 3940547)) (.fork (leaf 4071491) (.fork (leaf 4071619) (leaf 4137155)))) (.fork (.fork (leaf 4169923) (.fork (leaf 23691067464) (leaf 25301680200))) (.fork (leaf 32281002056) (.fork (leaf 33354743880) (leaf 34160050248))))) (.fork (.fork (.fork (leaf 18322407502) (leaf 21543632974)) (.fork (leaf 22080503886) (.fork (leaf 23691116622) (leaf 25301729358)))) (.fork (.fork (leaf 30133567566) (.fork (leaf 33354793038) (leaf 19933069396))) (.fork (leaf 21543682132) (.fork (leaf 22348988500) (leaf 23691165780)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24764907604) (leaf 25301778516)) (.fork (leaf 26912391252) (.fork (leaf 27449262164) (leaf 29328310356)))) (.fork (.fork (leaf 29462528084) (leaf 30133616724)) (.fork (leaf 32281100372) (.fork (leaf 33354842196) (leaf 33891713108))))) (.fork (.fork (.fork (leaf 34160148564) (leaf 19933085782)) (.fork (leaf 20738392150) (.fork (leaf 21543698518) (leaf 23691182166)))) (.fork (.fork (leaf 26912407638) (.fork (leaf 27449278550) (leaf 29328326742))) (.fork (leaf 33354858582) (.fork (leaf 33891729494) (leaf 34160164950)))))) (.fork (.fork (.fork (.fork (leaf 18322554976) (leaf 21543780448)) (.fork (leaf 22349086816) (.fork (leaf 24765005920) (leaf 27449360480)))) (.fork (.fork (leaf 29328408672) (leaf 31475892320)) (.fork (leaf 33891811424) (.fork (leaf 34160246880) (leaf 19933298800))))) (.fork (.fork (.fork (leaf 20738605168) (leaf 21543911536)) (.fork (leaf 22349217904) (.fork (leaf 23691395184) (leaf 25302007920)))) (.fork (.fork (leaf 27449491568) (.fork (leaf 30670717040) (leaf 31476023408))) (.fork (leaf 32281329776) (.fork (leaf 33891942512) (leaf 34160377968))))))) (.fork (.fork (.fork (.fork (.fork (leaf 20738670712) (leaf 21543977080)) (.fork (leaf 22349283448) (.fork (leaf 23691460728) (leaf 24765202552)))) (.fork (.fork (leaf 25704726648) (leaf 26241597560)) (.fork (leaf 26912686200) (.fork (leaf 27449557112) (leaf 27717992568))))) (.fork (.fork (.fork (leaf 29328605304) (leaf 29462823032)) (.fork (leaf 30670782584) (.fork (leaf 31073435768) (leaf 31476088952)))) (.fork (.fork (leaf 32281395320) (.fork (leaf 33355137144) (leaf 34160443512))) (.fork (leaf 18322784380) (.fork (leaf 19933397116) (leaf 20738703484)))))) (.fork (.fork (.fork (.fork (leaf 21544009852) (leaf 22080880764)) (.fork (leaf 22483533948) (.fork (leaf 23020404860) (leaf 23691493500)))) (.fork (.fork (leaf 24765235324) (.fork (leaf 25302106236) (leaf 25704759420))) (.fork (leaf 26107412604) (.fork (leaf 26241630332) (leaf 26912718972))))) (.fork (.fork (.fork (leaf 27449589884) (leaf 28925984892)) (.fork (leaf 29328638076) (.fork (leaf 29462855804) (leaf 30133944444)))) (.fork (.fork (leaf 30670815356) (.fork (leaf 31073468540) (leaf 31476121724))) (.fork (leaf 32281428092) (.fork (leaf 33355169916) (leaf 33892040828))))))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem link {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨bLLLLLLL h sub fit,bLLLLLLR h sub fit⟩,⟨bLLLLLRL h sub fit,bLLLLLRR h sub fit⟩⟩,⟨⟨bLLLLRLL h sub fit,bLLLLRLR h sub fit⟩,⟨bLLLLRRL h sub fit,bLLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLLRLLL h sub fit,bLLLRLLR h sub fit⟩,⟨bLLLRLRL h sub fit,bLLLRLRR h sub fit⟩⟩,⟨⟨bLLLRRLL h sub fit,bLLLRRLR h sub fit⟩,⟨bLLLRRRL h sub fit,bLLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLLRLLLL h sub fit,bLLRLLLR h sub fit⟩,⟨bLLRLLRL h sub fit,bLLRLLRR h sub fit⟩⟩,⟨⟨bLLRLRLL h sub fit,bLLRLRLR h sub fit⟩,⟨bLLRLRRL h sub fit,bLLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLLRRLLL h sub fit,bLLRRLLR h sub fit⟩,⟨bLLRRLRL h sub fit,bLLRRLRR h sub fit⟩⟩,⟨⟨bLLRRRLL h sub fit,bLLRRRLR h sub fit⟩,⟨bLLRRRRL h sub fit,bLLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bLRLLLLL h sub fit,bLRLLLLR h sub fit⟩,⟨bLRLLLRL h sub fit,bLRLLLRR h sub fit⟩⟩,⟨⟨bLRLLRLL h sub fit,bLRLLRLR h sub fit⟩,⟨bLRLLRRL h sub fit,bLRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRLRLLL h sub fit,bLRLRLLR h sub fit⟩,⟨bLRLRLRL h sub fit,bLRLRLRR h sub fit⟩⟩,⟨⟨bLRLRRLL h sub fit,bLRLRRLR h sub fit⟩,⟨bLRLRRRL h sub fit,bLRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bLRRLLLL h sub fit,bLRRLLLR h sub fit⟩,⟨bLRRLLRL h sub fit,bLRRLLRR h sub fit⟩⟩,⟨⟨bLRRLRLL h sub fit,bLRRLRLR h sub fit⟩,⟨bLRRLRRL h sub fit,bLRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bLRRRLLL h sub fit,bLRRRLLR h sub fit⟩,⟨bLRRRLRL h sub fit,bLRRRLRR h sub fit⟩⟩,⟨⟨bLRRRRLL h sub fit,bLRRRRLR h sub fit⟩,⟨bLRRRRRL h sub fit,bLRRRRRR h sub fit⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨bRLLLLLL h sub fit,bRLLLLLR h sub fit⟩,⟨bRLLLLRL h sub fit,bRLLLLRR h sub fit⟩⟩,⟨⟨bRLLLRLL h sub fit,bRLLLRLR h sub fit⟩,⟨bRLLLRRL h sub fit,bRLLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLLRLLL h sub fit,bRLLRLLR h sub fit⟩,⟨bRLLRLRL h sub fit,bRLLRLRR h sub fit⟩⟩,⟨⟨bRLLRRLL h sub fit,bRLLRRLR h sub fit⟩,⟨bRLLRRRL h sub fit,bRLLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRLRLLLL h sub fit,bRLRLLLR h sub fit⟩,⟨bRLRLLRL h sub fit,bRLRLLRR h sub fit⟩⟩,⟨⟨bRLRLRLL h sub fit,bRLRLRLR h sub fit⟩,⟨bRLRLRRL h sub fit,bRLRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRLRRLLL h sub fit,bRLRRLLR h sub fit⟩,⟨bRLRRLRL h sub fit,bRLRRLRR h sub fit⟩⟩,⟨⟨bRLRRRLL h sub fit,bRLRRRLR h sub fit⟩,⟨bRLRRRRL h sub fit,bRLRRRRR h sub fit⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bRRLLLLL h sub fit,bRRLLLLR h sub fit⟩,⟨bRRLLLRL h sub fit,bRRLLLRR h sub fit⟩⟩,⟨⟨bRRLLRLL h sub fit,bRRLLRLR h sub fit⟩,⟨bRRLLRRL h sub fit,bRRLLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRLRLLL h sub fit,bRRLRLLR h sub fit⟩,⟨bRRLRLRL h sub fit,bRRLRLRR h sub fit⟩⟩,⟨⟨bRRLRRLL h sub fit,bRRLRRLR h sub fit⟩,⟨bRRLRRRL h sub fit,bRRLRRRR h sub fit⟩⟩⟩⟩,⟨⟨⟨⟨bRRRLLLL h sub fit,bRRRLLLR h sub fit⟩,⟨bRRRLLRL h sub fit,bRRRLLRR h sub fit⟩⟩,⟨⟨bRRRLRLL h sub fit,bRRRLRLR h sub fit⟩,⟨bRRRLRRL h sub fit,bRRRLRRR h sub fit⟩⟩⟩,⟨⟨⟨bRRRRLLL h sub fit,bRRRRLLR h sub fit⟩,⟨bRRRRLRL h sub fit,bRRRRLRR h sub fit⟩⟩,⟨⟨bRRRRRLL h sub fit,bRRRRRLR h sub fit⟩,⟨bRRRRRRL h sub fit,bRRRRRRR h sub fit⟩⟩⟩⟩⟩⟩⟩
def a0 : List Nat := [43893531317140859200334999466348545,29856945013238511299420266272559108,36348583872420101510567642270797831,249914984625695158228834904699001540617,337644439144631823594504201035474407436,26611551472501694385986224773140494,36348583872420101510567642270568463,305741587804228498985678562294759821328,43974660955555465882030788471492625,252573765106094788093570478387890655252,252573765106100831984798803976665862168,3763488851832612090560235606046,4536095224758256227553485590559,36348583891762914624401709066096674,329669314529127012267222960764056244260,334986226631124635566015799560618381349,249914984625695158228618696732784168998,2177945403340812686520137377560824216293418,38944762046103104174287087970193454,252573765581478272060221599536183152691,4753999269073820604872522731572,244597423595527730984550854077231665205,180786691055414826934773596026428461110,3169205089899514502266808700983,334986226631124635566015735788138663994,140940972092,101211738173,145237708862,110339657792,3644650234838908657026756776001,2439314167801031911181859215795346656301124,297766625527204496884829708158133866565,337644439194149424428049649083057311816,3644650234838908665822849798217,337644682622688424010962916457897136202,41216362200273177183272971102195788,36348613544294680262263128614473806,337644682622678749505226878858565652561,271179793743935201530920368754601496658,147387617363,111951056981,29856974738307892383682901658996823,149531234392,129667010649,28558900526093217473228474466439258,146314006619,139865002076,149533528157,136650199135,212692057483959033993285391561339703392,29856826167367962444069992996016225,212692057414605377573633345066795798626,310722272073888647323062373,129667797095,146311647336,334985983202574757716887362800646361193,334986226591504509679515277860334735466,142013272171,3644632100508856551023087980654,3288099321908733349556975439985,3723878398533872701730916634740,30506011848043778176203174583111798,3268289863133344097525284802679,304677643984648196863725689,28337441763843861024891,28558900489821458316007685877665917,37929982867170267762818,303083537579696611855188474320744878211,249914984615784383621548223609961156741,249914984615784381850534671952799076487,212692057929625910616795628322530791561,329668097554835392535778668967513034890,233962301564951795799709967101868380300,233962301564954213651349200758264303757,39674790119581311752153971198857359,3169281252668872079474821173392,25962752021863400093065534578921619,212692057335377215059369014069516308629,28559851264039846780347651235778711,265862232723678546680097515606527971483,265862232723678548598829126245079847068,196739374353883778023159022993400926365,265862476172014914599720371987679809694,26936109646286007343011323707789471,43162096766047774152942870219264160,271180036964453118732863071963556090017,24989711368122979023220606944546979,244597423605431251298635693903765213348,180786690857339584946068513693184037029,144701558950,1426203646406453473859202191528,24989711405599679323150328854581417,1687966048854480099623108216665793750470829,204715716399240931660975290657521897646,35537218121318102535912649942208695,2384862337841872043820618311883674622726328,119644556286174483091781704285918695614,271179793743935201531046476141237637312,30830530399284353119650688324735169,2376999633872701353405465596099,19472826683277828616282529069633733,8564493512351015825575549011590100192613470413,122967626552943814532454370576429584600,41216362200273177273388948142854363,680645157003954880430770653392777815101664,222468621116504702110503142,233346445348441851943293162,16876995224699094920691357011415276,1782706200384914396352170004719,21252396712514193821936,20528096407643870416335508832096502,32778473683437399161717882312298743,32940752769725387914361492013158648,33265310942300775141890164678824185,31317961906845500442008207579779322,37808808416700183469757949964554491,92451085595566176916323892144668652374507449848061,165503895973635042985408091934221766918,1782712243390789063004150403336,14766852084827947504147050811986189,3723878398533908730527130325264,93547390294867470879470130065559219363692431905047,1225163409777651355497470777062224149713184,154873317866511833282483166205365031209,137589296963963814097795986336873287986,10348770932213111318946601275159051589010952510,1916619181397263761677444477648916854706496,2545508197900856370166179139906,25151990491887668129863527463326020,265862476172014914599720371986606068037,1377582666014979777215499101048174708625758,16877015066798867961951534610649441,337644439194159098196006006725696950633,16633309200216116923939031114944875,329669314529127012267078777397937967468,36749247195021419581805,334986226591504507318584238012697940422,334986226591504507170451836862151266759,6106001066721700481597813959275426230934344481200228372961,165508926308408199436049346892853776872,17363000510473306802512033401115115,11419337388782131451645641081158530372546433520,36750364153705610711537,17363000485084535830556362831663603,6277847101594945748872299825586087389975732062375046124031]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9424284377808613162597236829442681862000728160374776735827311779218452683263837050413623751729728494623018672159417968225475864781625264657575412382383667098205594834743852860747656595974418218078071549042428626203057201758415566254402926204489504438163929149620163816594105070490400219112622276381245171325183676716936830371470419170090874213987905086148975323099580998976207425878483453221717110570579827924432391453006261354427297028127192957744691883125615936561478362538461599823337564376954029192952173775903953135604724418373500474485429874266246040793433372372325712049372592077088547675252750860247269315262332793994653777658880772978674325336631542178701412451482826272745407853730955287579520835935315150467755546527110037989555729085807108767067887453160672699223892946871205734206799581958588418739719324771651302352686727184391429817407756407233636721116076600397652259543812475882888619089112260162943934155795070708720828794616384579394850655644290953793737252570842697738799866244212434661828035574793461533552987754807087722560736668502432857066933722296462659261650180180309073621873045614416397071039551075477080288625292934344537640400273653732103414809547847246477004592011754231208971644789603795367320090463384634816693973186029232946103408680720481117360993883953659246972998186845665055723332539221680321210149869742203821361218607988589481362395816003603500014167463394400200174533214483028271705301758568565692854380893943257064350736967497520657535491067376649858580376007254555358513973637052428545433107775154496689742922056050842541293522556076095334745841918122116582228638891771829616448592997691972562492544960118783567012454924992815486350702586548606541085026298116594036690718906337293009975678495622331137648576467165494038033137750557809523226479841208282278221557022330279453014444881154199051153503452795172219580764363236608354824212865227024882823900435946099841348831297918131866159463744069197136544056466768896284418219004306735510015680331208479822502491383406324747839415010550138056948178632076574404592259854872920363381749671831647321656332324027354286808618277571069864202843264276519728527169338659458818493087056510617406774422233504671328287986815389152319992340010100620916005108489799416480617001547835680212169194294729527239723874170250964645182958422420206417959266829580085618477086144189509956081354230537716130789218655370128663589973781503663805809548682559190606510919993778732752943862350247444847554818530772608141619235036023868525323761861977880084064903868175009366685490126319599051705214008581002271635615666801955105889570390346457629434481119301099206693641927154612887059762503548542105415390925826743904643576587294507899618275772822738741899232270617008885981301359477962637025110995549022690610057258724360243909602158776034722837991643858634204321953186525043367218212589413097390615215445127869334742702894398761333184437733710693942808297323373688856515631454150371699663079003749493227601684004693622046343556157883571379557215161059058914209693723861143902922795616893631392941168010917257719997284840756980344335125033226275845990556900917423973779493586572278416352793995161380877624027107041922530038495493460231795674606482801309861728336653866445994030212581130956169651401125149769700962840966576642009165396866297325902307787992092212826002088785208008835008635348953729574)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [319035490681676628510171989515533554184,165508926308408199435779130915211547201,297767842154862020708585894520412967523,165508926308408199435995303697325331046,30107680650190725419632,1802583359596551916773294838406,29856945013238511299349896722158286,6155247451748783429618458263384118304050191194498573374162,212690516010896621932307325074059301600,37189807122654071198433,25962722349988821341376621411570418,50423787124726033855434410093642697186673718312628274241573670,170161386562903466761131808088163717939,20203706546543952426349813718684471,311059148824479106846075963685976281950,5934523216631897545218722287661325828012691576040091915107,138792768356,3383883084168540318969989251086161471133479700122887935116327969198959,244597423605431250413191978365706736497,3383883084168540318969989251086161471133479718258546350954022330012548,265862395022569459364472591800288678789,265862232723678548598829143839681811391,27720770133360427083014613584219560548313837582833443213441389120010163153,27720770237027214194250594239982619049426919396745802748609139683096630227,228898021560144034855699166160213192655083608206431356352426846008279952364502,8037395781948265305352420283923140025018196723212495993318533551194339581898714413858239563409518890377024511]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 105573762601799830430433813187513452673456090459035024829463925070699880674762923722851646899249411293437074913254985040651705526884223866086630645707603210528146250412742697633646427373044960239352581460086391422633538828572268238406568054832072310829239280322020583635477542767977388231714640752137270167241977857921687561425844625546668019252437893169986824613644179146592934711835756900961454334533774076451142309833418605014639459613793382943681611210046471063400250816649013349753486974281862829912706507193059968767547953174165743406883797220289898961274884043997897294909873927525762100853320991344440685245333344807732047901506333499897115687022671781217290022065446965884058181833601818950608776815838000115679968488313731622404286513165786486950175175073566952733148473723844875667708460125607749745814116851925151913433789217321011754686301862333689277391499515711837245563698434901624437258273035784984594984352510017402442646109127127860634522276339327505461747197905292154389497741183406000617718105325951691232504873433678510107605561185926940593265660357649165913222883401871958971880801485904227929815485272659307801464785301716902321954532777609235173060103888066134112446138537443845402275737865679998029703289580644360179859802123814943195976755746908605691061046748133071372682113944199767120128706339273461700632858140043443340359901435145143301088404665402955761379512656982879757953730390752040885016073885003884302388545533684458649334230048947088403463189912817428890295168163121296734679968803732373414863131840323061771496091880830438193287052380547565942516820778850615052107708888042830130370990418321633626287485790300743950635193222426365174758797528051655377311667548038108573596519532114499713807136728363645189587159061581349833162875087228081409855206785347729157814317301753188435449689889928018790170653617865966959590294730180643401539411119467758686056985003463416637488301961645889960663012140463332186349584155806905730117258620893891586389505044645853312531665563545092126718263077211130946967075921439634773282260718735206234489039663655452108575049135589751017501171788874251315838242635121637879539125127160968529053952574461815047326334036216042805389076418733584674654010861216090276059664209080749422749338601038099157707249875699574350872316726368807078899595914119900768192388012977536033013247704862923211854679883916504786942798407586740984384455435513566145927023353653324994044956977154001557019447435300433718934062910559815601782163282534085378183944044614657616610379046509397043809334073773105299034607014107549484551502490672123779601278347954456838178501714528190536791146186832487467845664164811433225541597355179760967973985028971689702172280710129791880978556401719432421658965866121469585097912446206027112743634815769804804989667371908747048173199762851600730461187896954581759690661937317181453507307733904711419708076234644512)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [228898022139832253738014713541665744020379058380504723404358665662825576371212,222464489045832191170941968,32454242362093741088905258800256055,15239491536335597270933738394921759241807338244135039982270647300035327953781932528950,14605048363887233698891799113864505,165503896270876055057247305765144859963,37193157945933307680060,2341300877963929563555027474510490168104253,9278204467002243608351460185122429020720862533,4575694797429831507103958144332,29856974723800339790418594275792206,319032975336058724851748547628803036495,38944454997077333360948870497736017,11463938866546901962296727345248313095223874905,29856974723800044570451421764785499,24794604008202322941276,25962752089563983969351706162402655,271180767438245461506337321580575331681,1312278362197861317354473556595408277443952,17363000514100084261355920925234546,41216362196644038415075866221909363,550801974758367244668468641047492573866589324730537336,186099059372715415875793672038934680953,1860302159825125810183781958525957302161677242579424613148809242689201853356414372,8378056113286063823267690787433188624419305100164209424972329328258547239457485232204728626157046,225985959678009861941595997354538440183,225985959727527463070199269778606626297,80355239710121560400714310350613646218325939166917765529867775]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 56816035532725465274319962710208449603130927854196535220912002075066379248429245749857622972999157299161902276610794845886738212648535927667598736660552663724788380083481803476026335509188140878256069254172394165969710153669002040132698145674457635921526316811471192030641391887963407063556445452422168768985513360562930950530787384113034222146606935677223367568344223813459985742039811366388725037220091510385468579249164765495361736001728459356967221040428543126497020896002061389777614111956789015898685980809761325184226688618620425880060278337234924294413973378859110134011085997911883647710305965844430036914264236217969414492311570434169306222862235643064262918384085013941992839422682683171220159250888339888610789458285232679124429191721899424529638787276625529363410031541957116604528400867798999722734815674868205966786871778458460786503621579150649338085687840008658023235393375745486398686301810088454945926298205372723046230991277803496727903266857523215712555756748910431403584200234019436521644967426043152715492412822083218253746632729942257808967414632577611609734856886395869434653013985462437169979321687133101146859476805751772598665867377262095193564420983060980503457869212989621530681791910366013042651491167575596442719224727705152580473856336183911572650810453885376447153449518913279289794496930391063842993336310100028420699422669746825580596006846465140768639658398137947103300996599836915049174644718052609472736766260247826096909963033702706963944312150327124944350976960599535924993724206745695467347382594231169520130031100809854126196520576516176979082585081070821951180653382202259795557644094559107101552502543828718803901216996837761113260422512725267420758510554080271928107983539259017384187528940533582495039112848491190790716771346442636566640595373825413169907857255789366099445845050629275721383652765253936541030023297699847475474860390198716088963640846840663829153642056101930113523972335475609565056609550270908539634084620405188392044127492763047343199328960782342591856864366397153584479535123663776598809690463271099898451581632683713662945235907017979495382852986265585499218788204945264349614929181693009052095288021205127911756489117499899695718382090249011629973675437652023702076868878867999563799266323071064226957992630819819391914264355583841706715765693647836149862955503546417784472619283275247636058669242037011223579487577850731915338184286034092927806078333042171970527599616501983923025722049848314935496068469130297871142191894075548429254495789003064495995754923086188944289667682152534295757846116767827321301543217703125001615664198511633878787215953546677375479805404355597454272848948587943995754842886475701259716601930011386632634404111326100045310033827032457205914326916796826617414029835466981426634505376106352239199265)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [19472380995848433136927741145880152,1860289494181591463737028612661347563697184844254765622835772375492593744357725785,88431287059663199561875595973254363853903456999003,271179956122054270383555546618413192796,4912455596463784758257670166110,227086119895213801725711500569012153771629009308443059519461617900442932581996,25962682735907564155164629111150196,17200444091763938610147833189340791,4437082994599965164110731023999,14605048363895055118379051963750022,36348465030176330186136438178846346,14766852084827504512073304140519052,2221506200552036980309000792616955120719509,1860289490868726249100756734019210825656445195384320510387395270370920417560991537,79660492936459243168279190775188774686678399424307,305741587853746100557093773290724792143,6155220518465949107287384942324437264873314274700580460375,413071665891316247504579425643542790100897020740985623194078648155,1860289490979181158826207015291620843600645034317451089459273956746309102093834076,165503896122305115127541880032541644637,11107034338711237325183634551321597627848562556,15239654609598701304661882421390399826668420031058415681928648852626772078603310045110,421297380529373431731348732318263531362363984205891598900777293768,227088549876193710212411141302859363596514037946703330576181165641434447058924,15239654596025008389081721430775311694604162454294285934011263254032276039349882165238,6155247475500816785547821189868121776661245115037928495103]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 109723828960274359209765098051886400270156643760298827968622546763728485666161691410446115594961122492859298234855786824563348966997174356305731248237608394986029793851764685120318334006667301220278476165940039251675569633075239069936116467234169302586111685684278731106649290187108944693424297062065944966943977227915974873316043867905036781712790940225368567266725793281825646735439674470093177934201699584408408348792479615218649460274728404397684851571843317937605459664240262291080818021353189764715968863857518988389087798403498731680786311925304686594971053739794133092652961111192968130426389407408919165573893868164722232183415003750958209637639976067643676293484530816406579179205330939743608400283566772060077155355550921256110565093780834049462501807452905978052019921505254390074360128068615290000373358345531854488361324310862878853743598279420789378788255414784938765859057569277697163543232716677765003722096064014084822339470482334415857809412913326872490637687888207024140803402561910174001744320495596992427627226293274401234537873892090765362457904394735937714895113642881390640804387600581013145626724754180638923320506464628634892025175214578949174002121837224996723319463540411998843587576985474888522473598488869628124829749915667983294764738761860777101868053621387440948968134087806604180724695881563561183915264424523019390599024107285384367548367799166835624150990993511892118000952003028586122703260557088289223889931251762703899938142454699356018711663268366147148488984531040866608832792838232414549495378108088509706767776735491476718992854116254916932515121594064416743236612418888109782377376603728955812671634178638219952155909159848003007521943673901593789264850796203715031783721072431678636349749131232155728418144957094431565646408235491727671449962052340372282404879576496291744865003206152558046538762702957585892412734500648338100184445088298779726869942576123084066869271411959383276387715627617003366642607531359742191820878128456241091963406714166185333142918133495174840426161635493830096444165798169218652369432440551091306031507067303105726376699790181958758193211736912101705053548624471774145529962375241290716380456728700215219943537440883480478826864004109279737263384771917763334820519208082643176014861288328165743210165023441582514569614792401488972651847900511560131792518219824175309296374330844060187854005908952798240948824389849379152423067277073291141959071684856651965454604339739759318810234895110852519099523203604920320070270098282300575904135978131589498035403809494359647548646679153735359861519820382052652515298020517612696274991646690133874095191642559492850323122939380505757050828033156473205467964507681838528212985562417079801953734653454965514079186853386907885292396768586506938022555546342423839246773985531704760181713845008068297014624593698637623806120997698951420721957097504695432734698072710933087458084453614149119000618554500884170018089)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [289791500822561956476607493682885171217,38944762046103104066176506045405398,149533595893,337644439194159096572332202881644894454,227088549606556396936086355617951514312825021132652573974353995439859107469567,311059879228909325849004238567654431061,3383883085575886149974744414444396824691864758973475951145959630674371,311059148824479106845913790120268011972,29857420382214482455262158650776014,227087555755013347501636324739568673350139056549137705334213972875524962359773,9321602670081774421513805710121601070447957532314899395301726591318010090050738361542877083920541954292685311]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 408168111007135681564160570919545238564770893025394229945905983743380753782748850552836404428317982694605897092911659612005275360186905707307388222185385273320466188835753078341550462628156773650287084965747376066629127458199941689213700864646979560166206608464530686718366079093998125185669646939814768604579126969043412646077187815767040611743533371938418668874447004555549829759953339621122590123019938194470072411774389717281545032167725858629538051473449047624961561974327938491712722160388284217434541899175599007640143721627220900331625971225071825791775437835262987839773426029676146244513559331949063305475135652049278108793168361825340476337228822961145128627680861030052384128622731150814847896108032909880868101824197044157207941796803344858476499540827084132676121153848410601398750179818960593601637823821979952063549966198132849910074496687430664425717758284573593674181780033915463428329027561603108875092869817200926012543794208856353518701968846851901737804621053900150814258453382828580229053695417259700068327899279987381866604982045078601843685090452726286547664083389301362975205505786020804424979157684000789529227897971226606485810456299645358159643540854160140554349004571243309447920039975372223376995304432496645992389568122290619266890373797112462775997926401508643598035738752216018511822805263328154702913945409689575153067614055157355239171670351365867422941612796699247639073174717484414017250439529467681199282155108032877070515054868691547582580291099844327398397456486616029995022636888009987628287292119714964538336930134189780154950101825387202048973409964689674820855734650713677218724561455738147486383344060709586376213749279538003962869370500617309564263257777027317112754838971740822230416917870312096124236073049585862843616808121537736552767095409638365290260876081659819586207500559681486312488197418967016337932399169256613111497588899769762350139444571607935189624841397087456178664239404528128826693987918060082492429914020818951579499279791006272989039965552848302760266106079409176448810479674292759880065715497088562577634728542890586504195026207593060872688668962303264811127190505638920108504307125150736367869699274969093129029076702756765565607032158499493368546445421907813809759989069490442762900702908537737773628894796581339829549691759213122170496340715405777865962598037106297517625566468191568853836921483813265547033392004937733639040305213132015849045154103456159511690691098790368467383009326323091559868988283942004685682589637368895519052348812740504258125218575693944685182644606435494089853797196881733372150071278075743178595780259887720480951184922796096148914826057179416918491871124283913653218220758727360883661351518157178965790160105853800997013167191422895048212799923587486369348233766823108887548340968618313585640290678199705743832754228594174411146196)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [227087555755021575426280080389547612561405246204276222629661038936057121446413,227087555755013347501636324739568673350139056549137665439661925592762197056030,15239587895255608055672051894407549518514906327050373273053545263312661201510641801766,25962752089563983807211123655055912,4952060006904763897976056322601,22068687848796335998934887491476011,35374632025900666463176820036082221,4575714140242945341170752363062,4912455596463820795857493039671,244587769029903480873579303445681707578,2177964678688214697677821434996383518562881,45191130075743243011988127459416642,44542568424457712653901311507503685,41945152189828673927506035142105675,372204367044940739490769006057225263694,38133366589275718217158620500138578,24016036850396227171037260188621399,416363076617914997764791393537212502624982666956253239169484692056,30830976061325863755319076650916443,2693952182760441666778899552863,40242687689799242288995239051303522,291121134486348403863161126539186870883,149534251620,44542092968426389558421815418264166,28558900526089675608296528441285226,233954513109726621992815307437795220076,26611551472501694331934218119289453,4476666848432088471460024293998,265862475864968302991017218532130724465,249905249059177049409469909313231002227,5031294213457524220588436396660,3486193907448872446047302982261,196739374353872897248060642359234534007,33833218411203021913760687714835069,30506011848043777960030392468937343,38944454997077333451023074685098624,44217812128272677170821680373275266,43486615319706200879726026239842949,44461201043516497215909047388707466,44785719597174923942692203409283723,45110475893359959425771834543512207,45434994447018386152554990564088464,138793687697,139867363986,139865791123,145237973653,145238629014,145238760087,145239284376,43893055861109536104855503377111705,43893293574614250444038524352699034,146312960667,44217574414767962831638659397687964,44218049870799285927118155486927517,140938353310,142011308703,142012095136,142013209249,142014454434,143087671971,143087147684,143085050533,144158792359,144159578792,144160365225,147384474282,147385391787,147386440364,147386047149,147387488942,147384343217,147386374834,147387095731,148457953972,148461099701,148459788982,44866611522084816285204971438840503,44867086978116139380684467528080056,149531957945,149531695802,149534317243,149533399740,45191367789247957351171148435004093,150607010494,150605699775,150606617280,150605437633,150605961922,45515648629401669738771283479993027,45515886342906384077954304455580356,44542112777886345611356556604086981,167498630502384936122017563281205631686,43893095480028267547037878207060679,44542132587345121000604190248213192,131607203006126057341880513773078518473,164840336789901392364926563971716291274,167498792781471224110734178093350722251,44461220852975272587126889360792268,146230333572347556178044010528775215821,164842121859836052098172418626199362254,19148456740462739700920832449977039,37192095212952838642385,50423787154661241454383979504201067197093922685984190373141202,25963197756440607443559670334102227,40242836246231619887554211526122196,4001278525810229389858139904725,4021087984585618641889830476502,26936753373896771997326899487873751,37159692081219635016118158491753176,309729758638744421959111174731772566233,5031294213900534324130001361626,30830976061325863755319075576126171,3644646608061341711345616722652,26936753373896771997313700248066781,3169281252668908119266956417758,3169281252668872081673844431583,4437086614293784211702045219552,4437010451524426632295009491681,4437086614293820249297304689378,30830500683885788332523516058835683,3486193907448908483642562452196,3723878398533908730527935634149,3723878398533872701730916670182,3723878398533908756916214700775,5070913132336810622118589897448,5070913132336882679712627825385,5070913132336882697304813869802,5070913132336882697309108837099,3723869935610413541557664488172,3763492480381300689683561192173,3723878398533908756920510716654,3486156430305742534773857852143,3486193907448908483642564025072,3486193907448908474844321946353,3644650234838872628229737814770,3486193907448908483640414968563,3327698894432680633322242054900,216680227991626147812073671582868937461,4753961791930654664802058640118,4753999269073784576075503770359,3327718239459457803828834081528,4516285764802221305012859181817,4516285765982939033117443496698,4516285765982939033116906625787,4912455596463784758257938602748,3941850147122770305940413684477,3307908780684068547398021356286,4991683760158784831759117458175,4991683760158820860556136422144,3723878398533908756920509668097,3248480404358026903089242708738,3248480404358026903088705837827,5031297842006212819711761980164,3882421773157893877671758273285,4991675297235325671585865276166,4991683760158820886948710456071,4991683760158820886944415488776,4991683760158820886948711504649,4516285765982812925730270485258,4516285765982939033117445462795,4575694797429831507103957064460,4516266421989107470946063883021,3565412400770423373424914340622,3288099321908733349558586055439,3288099321908679299764377230096,4555904681762703998716461062930,4555904683533645479585176230675,215350837716757361802056450171237145364,4753999269073820613670764813077,4753999269073820613670763240214,4575714142308998702820921645847,4575714142308998702819847904024,4753999269073820613668615756569,4912455596463820795851050588954,4912437462133768681051288771355,4952064843050818288247933377308,4120135278462438794664872516381,4971874301383395579727426820894,4714346501600092891192249686815,4734189810298395324043813133088,4833217762395335503453114080033,4833217761362263787724288039714,4437086614293820240499064183587,4437086614293820249297305213732,4437086614293820249295157205797,3169281252668908119269104425766,3644650234838908665829293300519,3644650234838908665829292251944,3307908780684086572791647116073,3307908780684086572792722692906,4555904683533591429792578018091,4555904683533645479586786843436,3248480404358026903089244674862,3248480403177309174984658393904,3248480404357900795702069697329,4476666848432160529054062222131,3486192702064917763363886340916,3486193907448908468247252179766,196739374353883778023104979797872483127,29856974723800339592255804840254264,29856974723800339267996631669578554,305742966938750860027394045238614334267,25962722379003041012127721604520764,4555904684271605314527447882557,40242836246231324739633639013784382,41216391921713714539212265485671231,4753981135186490356633856154432,30506011848043778176238358955203393,244597423595527730984550854076963232578,40891843652658051479112226904382275,40891873368057206489992163032308548,40891873368057206489992155247582021,28558900523671823896985485186177862,30506001937269170889557269914819399,30506001937267399876005612752739144,25962752096817538851015082238057289,28558890615315806443588754417818442,10170375857001016433112958637201111468789570379,40891873363220765035519318435797836,175400714450346771851381695739424308123924785666893,85507570030469993820345026951931635611155334536015,30506011848043777960030392737831760,30506011848043777960030395153750865,30506011848044368562144912617511763,26611551472501989533895802172480340,35374939035030261663501614721932119,29856826167367962083711648692476761,38944454997077481061004461380475738,36997412994932974555177245632371547,38944771949623418457329287430151004,9024219781820356170262078587832506641950186427356797246303,265862394982955378107340423002442963808,3486306342124979222029353884514,372202987712335879953086845153663130469,37484250253796350409202527268969318,10544766670267242386942714080437423178983288814222006819689,886073374391403111043590286459438851384822646024969069,36347989610424589072672802137447278,26936753373896771997313699174062960,30830976061325863755319075576912754,29856974738307892383680701829520244,364226159017851684748678645383053286262,91714892801540740355956259979051239932860737854330,265862395022569459364706811967606889341,1481023850745307100354381416260042961984382,29856974723800339718400574065515392,30506011840787713996911619969031041,37321812696675042520708286523022213,6155202574516585540812355049533258839207030161288077089672,36997244631460116396829827500612489,37321812696675042628810070742702987,11770942771933746296432997688884831961569813430539111537552,372203474579307724337596985681841822610,3308016377443467720003592461203,3288214172222996153545508920212,244591987919657472651178308204752182165,38944762012251852933385782236814230,40242836246231324307301269732039575,38944762046103104066194100110498713,212690516020836410021178806148493482906,212690516020761455292052988652118088603,38944762012252443301271329315494812,26611719851690145441419647567272861,30506011840787713996916018015607710,1341079759840499971006083916684386130050996685400185759,30506011848043777960030392469330849,2983763960869636727382828469297625650797474,25962752094399687247816819930995619,25962752094399687247816819124771748,28558900526089675608278936253897637,28558900526089675608276736693771174,3961659608259324773984574413735,364889393821759551409513062005471812520,364228999129663235844817212244012669866,30506011840787713978897221459549099,372864761796469046646935904367153879981,416363076421755568533957488977645265887514107243790423416812182448,28558900526093217473239471461768114,253903155390880393487528392235268414387,38944762046103104012139907586726836,37240900967143111301280301044538293,25962752094399687139712835882326966,10170294183915800006116259172785885638703029177,25962752021863695313050305719442362,38944762046106646003185838929746875,28558900489820129916229604101594047,28558900489821163078034912025484224,28558900489821163060016115469491137,25962752096817538851017283140590530,26936109645077081523396694264650691,26936109651121710621469840138181572,26611551471292768566375994720820165,26611383109028836191610010159291335,37970849813664483122722174388542408,3644650234838314113696827481034,265862475865002155865607695309296114635,28558593474646200891813440521247692,4516285765982921018718397144014,3288099320875715681430851165135,24989711445502495691966087917870032,41216391921715633288841700593540050,37322139533397595678552304642300885,37159860451945310204367207345003479,10259508055075054223774977960131115539600350169,28558900526089675518206942095875034,38944732330706457938591391767600091,36997581374121130480728698708564956,212690516010896621932289288684243524573,372204042546194121397460360335843204063,32453905642403350847595833979313120,28558900526093807769038834514271203,265862476172013705378482625205320031204,37322139518890485843187749662104550,36997412994933269703086823031708647,5031294214637899650934769097705,41216391921715633288755936536468458,37321971167507623768772758745553899,24016036887872780005138174390311917,196739374185455023465907422772567743470,196739374185465903798283954435140099055,5934523216631897545211412101720762143260371225060806597616,36348613616830967308897256181636082,36348613616830967416983647238527988,30506011845625926573037906215738358,2989177901871841599895087603149581851401207,4437086614293784211702042041336,36348613544294680244259755021212665,41216391921714895419063365491629050,30506011848043777833923005833190395,28558900489820572764194761377586172,4555925234239507208155616025598,36997412993724048717548217950149631]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 502474404947632865876250086284252492849417656155301185372585802111168014939649911212694107627802274579086327331309973249160418949186498969209925087057262805587231277553496161150283351950666580905865298177504634295843452658980712426985239474220419165999216835508997484569961929492325257146304729363224166218078805173489615475834957442624395627994511844422514010971719061898500855295272688458800495400471258269820918367815092547768458683222385231747510916906155732719120131781351889031985735041943079540177987559288325333273960195394316113875572588325868133703702522711738269633720012429736991879837666763537058365131494642652804745482578072083851499544459569030528718088529183174367607627431187744062171938827814514232532831940875473126268999660610007386276728209697709777850682121744690284950643397995766264561062182333667919258877767982914268796621145144534587734982603468379277404575202620154917717379347986024554811638023393002710263668592684080952858610584997247374289304491132040176025916736692633995748469473055617945195752793062445725253179975952407766855387853788170392846827375819498789288453908754913657303711750506353213948627862603006310083048526012601188337087274949997899423351994851203358736575775984359777073312514198756796419225632506742635988208565039910671356794608704936540134372135177203209343842286532281082312357886814358793535813297804494766279768175717910793081816869475764547843776669930775484803981365355879580535396323255933487570422407070121967006798981456733010188033725558678634392327502321462893520277285084524748980722923651297175941351774840370784551906731833081716249337780413071431478291146157661640250780957788383037980446469584191466919498435271603725112029885534264691962749335957545679806810703616460630529275724074998236242291546042074836104896025548193839847457567752765585842710176256912089493289929017614005544310944731015878958648022570880321736513684030694145229713397901905105064033361028215757732563676532253867406613505497325966017272672679176568392832504923606065666419598639576633343885819946362080380708047943135654009037084814047311262663872918246196010030126515679103746596584389851418759692369109570918403069825895941640356384434672895790599490368828833285081347883763899789675452447298795037683363731558977659234558340343313221202117936257048361340516439724664205562787944965371172209998063662059820446070884798696115535743682597025983412619949996989324469001279169512350623230562274715312185822853982257616610456663417205377150314584592697525830009092269805159416876005632161587793868812852590429404696074153081072165451959897853371032443462994143208785176494544001688245678966539433679925651487698878241607982471531819432171809518176923554928792128433771769615716990555667684728266635718931232032209058507101376173617809630805310677732456781708164989839404729085769531554626530386709965865025829646356703891852446747581829991443985345121535928510880224280555921794104399351614509941263051729778635422649159308458641113315351519855401119727397304338166435225776695556505354677960007323496263375657289979556563470344496082999107234337062332811118045322804094241648566374920065346612045220658970502583304897676202492983985902801338523352862141937495411461933786632002644443889441507084872948856608739266908880362163203034295723259877996221637375302071781131338097569769141710197193624588015935320240549254460954186161075048693846494119621059635780333589656806342313589664950984281437357487243617765514481676997647704011142124101314946007118217430940222267422017051558830546033516635131640828071394844010988801122896147470751984776449528125765531254250659457565058390803618605612778030971353235234686499270927370039171523934974726230769000886611641805369469460336645075324435623900500929604173326777851237574418056820754355789315612694639107506619883194509269128775534724250780968257228376362503996476705613903677668005252632034141123316284522339822728131623318827433205609228801471698661906995069658759996144132172498778643326682808730106629403889683571109901144731500342921305701412137259211986902033933986564692993045865251392151645965702516858851950418193049725806048024866154390993722023558732388928506799042274244056639329537914803207712671456803691204500989787787117338183362665454291775348713995459723126576457635799612110182943068537592)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4516285765835455165716335205376,41216391921713714629284258033081345,41216391921714895220887385137388547,36348613544294532688325962169228294,886073374391403111043590286479992213703827217709571082,337644682622688423272516633379289799692,4912455596463820727671933410320,24016036887874255834744861137050641,3248480404210543035688134417426,180786690857339584945564070951157767187,36348613611995263976402144514284565,3248480403915305045320213470231,40891873363216485354801648857947160,40242836246230734317731287641005082,38944762012251852897356984680979484,40891873363220765053538114991791134,1611692281590058821290277942656384956111903,40242836246231324307301269463538720,25962742118343085792008941171907619,40891873363221060687834253123820580,40891873363220617479517355325955109,253903155380974455616898176337311636518,40891804034950016725963358953184295,40242836260739172444787531461336104,40242806545342526317202417183530025,3723877189607836898926196956202,3248480404358008888690196356140,88431287059663199562113333663126607758584455470125,4437086614293658086717048527922,19148842992262549350840910433328180,29858202820766044518222501761293365,271182714529760371142857923549102611511,271182714529760371142984030935738752057,13630809339457348391521168549583932,9991920881458518703523406581736140438629882941,244591987919657471765212080543328803904,138253991962742876746046859520825105474,364888825597367118773307309445687647300,2337505251030925999026462628938,5345925186646383832476210606973275168523862885652562025549,40891873363221060147329729265704016,271182714559505990934475874395163991122,41297402677987046171928926058323028,40891873363220765035455546491968597,26449272401930184010181749831212118,3486192698523052831418128276568,28558890586300848794961913619979353,28558890586300848794961922478349402,289791500574969112473386983034631887964,289791500535351403996074101564446776414,364226158998034972713555643951269649504,180791640716103037802978328794078911587,615378959296248039395662954,337644682622696886934710375181049502827,36997502145959058812132676432305260,40242836260739172444772137492323437,372864761796469047827527525084565183599,18174465227865396650437285044558965,36348613544293647100473241506716790,36997502145959059028320866741263479,40242687689799242252957645939317881,30506011845625926573000522282572923,196739374185451395950524763940745124988,3169205089899388377286107470976,29856974738307892383735677410909316,3723877189608053087101741964422,372203474579310141894088338353777876104,9456572320287570972196649049058566634117635210,271180037271499730046202059479529036941,291120891097433160043116065561255812238,1287202962679106736687261877917840783126101621098421391,212690516020836410021160769758677703828,26936109645077081469344695127153813,366884615009415469799334831305714670747,3723878398533908730527935536285,5345925185550525305981207515778695256649520970978713771167,289791500624483086086589599843102629025,353584951580955029456525739244800515235,29856974738307892383735677411695785,196739373878445893723133114597585919146,30505942512518736502702754286443695,32372647206235387304053464646655153,291120891117240200523801915211908848820,3169280052597579692217973644471,196739374185455022285189681470086094009,41216391921714895004714603023604922,40242836246230733993472114470329536,35537247862103076625400500556864706,25962752096817538760938691644267716,36348583891762914624417102766185672,4555904683533627465186666749130,36997412994933269685059215350308043,4437082995780556760633517317325,3723877190198438993646545804494,364226159017851685929270266100464590032,212690516010925636152086164764332399826,29856974733472189105285956805893331,37322020685109933053746711951350999,32941079624586255494952665792224476,6204293319849893417429793817512894948761965077322581777629,50423787271391377138772982226333828527467798485731192636284126,36997502145959058920225662143012064,4912455596463262281318677257441,2693930422095688636439908981988,63606787785857039965419,162184233775764140360870569237741706477,29856964820280025435358374872521966,312388539099347892855931011531362999536,24016036887872484803189796556545265,180789044280474099126541025832138448114,28558900526089675482178146687524083,271180037271510610378578591138880167157,29857420400348812579478538015907062,28558900526089675608296528709917944,22068687851210498055109441380162810,3723877190198438969444136557819,28558890620151509686007478711491836,40891804034951787901631408023182589,30506001937269170889537466087021822,38944762012252443193167342312889599,31885869375747747213878730615790848,37971087498152026168042080826957058,3723877189607710771739761483012,24016036908427175359814274518654213,196739374185475575499934724654927224071,4912455596463820795849171541257,233954513109758058639134019448673934603,364228999129653564438260295210615020815,271179956122054274515806374113321950481,40242806535669791036232736749165842,36348613544294975410161736666750228,4437086614293820249295156976918,26286993318060046896767398479764759,289788985605692233279457030375621664025,3724005335744968292979558849818,28558890615315806281448172446293275,36348613616830967290882855793106204,3724019843740301400874963180829,40242836246230734389795478748699936,3486192702655213573723934170401,38944762031595994230822947792100642,40891873368057206489992154441358630,29856974723800044570442618959863080,3169277634155644630609611988265,3169272790188170816862733475115,289792230989302851790598324310127549740,40242687687381390667784777257950509,271179956122054274515680266722927713582,1125538956478426860066823263979586331579035883639282998,5387822154583283352093532560695,196739374185475576975818374537202408760,40242836246231324739686415571918138,38944762012252443103079945596607804,40891873363221060651772470755106110,829421885018197189747188922314487992687526069657001245247674260803,2983740693862845586947964260013600383016260,271180036964489387983389212711083318597,40242806535669791468595893700566345,30506011848043777960028201499237706,40891873368057206652088755677863243,265862394982954168886372903193915432270,4912451970867007538901256019281,265865153450081387399248813215248293204,4912447133983083493446827646294,271182714549567412066698020513477565784,22124517209599111930889837118966118070140542301,6794577987854740831413374264273098843541893816443281488652557768990048,265862475835275876673440246468148993379,271180036974392908297564157524103142756,271180036954558061341822885191557487975,33103021987555305858152680596970857,271179956003212031039557772898600754538,26611551471292030678585444024491371,3486156430010504537808870350189,4753995645838190659735691206003,25962762000337853134059480454012276,3486193907448872446047034547574,30506011848043777960030401059364215,38944762046103104066176495039061369,30506001937267399876005604162313594,180786691055414826935007816193742740859,30506011848043777960023795399171455,36348465030176330186129841108852100,136649416069,37321971167507623768772767603924358,5397724465529006885500142132615,36348613616830967290882857672154505,271180037271470711399096540311254211980,366884615009421516494486259503613975950,122688150927,271182714648602611815201425556213865872,36997581374122901314107782398746002,4516285765982884989921915051412,37971087498152025915734948577942933,4753995645838190642141626113432,133427142041,37321971152999628327417926403071386,271182714549567408672370972777689914780,4536115777825355249546074103197,37159692092101738334143883918810527,37808808427581106196180563319692704,32291636405231357677767748917239201,36672854840491326993900825301065122,3644632100508784434046025899428,29856964834787578100638502636527013,4437086614293694133112160034214,25963197755239945819331059543711143,3169281252668745956693143199144,4912451969686361943163406818729,4437082994599965161911707770283,36673023200336669877675805619887532,29856964820280025507415978038271405,3723877189608053087104158899630,41216362206318249093302270859582895,25962752096817538851015081432751536,3723877189607836879129082043826,30994037522091017821621812698258867,5437272044353652465894066199988,32453905642403350847595833983245749,5427395123654208079483262868918,5358043881839388128300522249655,3486193907448746321066601749945,3248480405686318590380841639354,10437984803371554735417746909729934941390216635,29856905399158139304706844298485180,32453905642403350847580440816524733,2693952182761000181303219723710,3723877189607836898917606006208,196739374353835420990320394630884531649,29856905399158139809178172284902850,28558900526089675536219141582101955,20446629978206936536954855724293572,20446610168748161147707222080232901,20122329328593268078390187820588486,20122111424548509810171699703586247,16065332398208747234116273653947848,17850382516155707541265138004008393,10259578839124853719101545651851771107510689226,265862475855098635551324661907005349323,10170375857001340951666617063927894624810147276,168093117060717445231679977085205206027005300153807,1377018814961397298710094143140111630061243096511913424,168093117077052328071880808247320090990790454648273,116933333969643018812124374463653944861820362956242,201698645310836109598556115135171973215076668251604,163706025371154781616953599482190788302644208737749,1101589328835492696565195140116272783387132872851234262,13756302622016330773350780332153775620204559397657137126872,21411220025677096173264367155691443862783794649,1676260544721728074391595157167801099542558120644517340,30107338341437894401501,64492231501395098443230,26773830569670458164952863059582431,3644641772358171295239509679584,5546251880586926886283386461665,3723877189608053071708310248930,91714892801540740355956259979051239862490114399715,2003795266946437167721850401438327643315684,751366040181198361233567988748171905341772066311478757,175400715648140702845088484126985906218379005828582,2047372673828326108799360798565742073093607,28558890586300848794970709713001960,4753999269073820613670762749418,37159692092102476203906832300875243,37484250253795317373506799905512941,38944762041267400859782167568883183,2945621759474235434965819964046242109562352,43893095500583696027472894103887346,359572968685800409627670015769797959155,364889718409660825759134713597160234486,3169280043742926342063968493048,244588255807733968366131609368006139385,2706085570362084121282893066448140507815420,135573315069,2945613117869303584901006917244136133860862,6277823172065760183818689025659281948961851961894303702527]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 23174308270792166703555697515232243397557658425719797915046405358700192043793713754598485356276470022159815966482033277443305141368459769707726882821595734218873795759399787428560004520210219974146020837639276946782722608379657812559890191762221143019864630929468365107766776506344831161396983171368465934856060254578595296873096942948432750669344545495106596516416207312719589101729375641226656844876884581597593168472315635661248105079803271595717515679458243419212020360879405468606163068936753469149478415184993333731306151430863462577032987137949388493032818344515742082054700182657128287949374789696113211858556407101159474997840579546150109836209469950221209534449224448449226891053403186509945064644927979113251945951137189422460016578687880352671392864289603287731924711380237738960786487035262515377468518509512761467460080624643476799471687217130416672185443403013052741279905270169306664599267702013246201276681484932977212697552011965930964802133562158873656583403154485349349261591121035135542631480444894697363049705870955731701493791386155823256877883586973716743898951480551435980073722320462153026593799102092412101741514535311395740484386136655707611537620721492805460103323074111951564497668359022491913631300349131343992708210244303424821122740348064899089279386423903132285057609325778457977448471907793180932791920029517497517689075886044079248574078333948463122681383483295570345295127626600876621768038165638535411825844643056167430617261263738272900016078062620603439396022275011157263087644163023666554600213746231709286954772853049375386987592952717872613059887308619266570254391536687479872499414638877304024883532952945616066726269637420497862523797212753215422716679275752997895970901606381144949231900825410001942048938531938132137052252254604347551093783819858114711669946395092712533381187446036502197655991390548793618831970575221943914429221602506785643647904482681585276009851310784476002388578418811967168109198845437772957503554491032071308044272048049555880344810513064593450294466892486226904438171450687383384073663242794925359831264654575450356768840662738126430131072368603874490046916163654484937525551918195313684710998782875453694658752417385298201638420565131343849619854991908186094445693591784200308901631352843196358636043046610749559133282599709242962774647656685488239964702231102604935398031722195757464417298750667259343074427457492519456557677792691518275890421348783128700754302316866586924296806716079422601169018455925396644443131741210198407706662431233090759569135848531112962018489885658607706536099358179357517704241198470958416041365364479362444000538364207484438768561126950752731797586362157123861024045670329493183109673951172554108273412908281751760138130987143132826861913398649943189119016700534197941859929600802687130716743881885155390397087638992791572648866379438047299010849034027302088944241988244530333420676417227010902310746399108583160072027741035141625589325724086120542015375833063734023551256700673200875716028888386260422095107854916546255073710613013102232531811783842833003163125634127179720469865180612937125607674192125441922288778833909451489736036792185988161802247972834956491708333479252756097195225154171273967964649269135105060219726557149498248679808452186695970560628521254380720470156469527645651701515616275182866134803470814051643342966600375839283846460398220215469450410550236765365689366997735135848798414273284619374911377190936865143920065818926435146673664598815547127297744477615509214749539525643458627821977000145100771303062482949155952620420268239060770903044449108702258484219110762630859761750115317688784876830449181317062058287555726428758076443048710656103158687074271471058099159013366475496131893491292601366342243995851840133481776825266630566901930179369583477731473454268419934790374494456328856636611763206202206260491306366488560610622706201798469374326173380744630644335184919787209492662659335436277171174853043393952237977807842263791645855543448153544343500857270552281478023747204468374789001099610943047411461872325398095461808215769722529706384443060974886021526156221020207116234266362274843353337028544220596648016102089732782335979852482729483224)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [24989711405600417246976269611572739,29856964820280024984954437039988229,36348613582981044467807019990556166,3486192700884326138248160091657,29856905399157844589200000361733648,37340191655671083146772,101209906711,102823140889,244591987919657472651088181227227225626,24130462662916104515560362516477443636002922011,43893184654028370315877685861260828,25962752021863399894898354881601053,196739374353835422318485967937972248094,122778269925268863730902738883275895556554373733921,4753995644657599039016400854562,35569376273392911097379,13266646359506584293234476151115174969155659321626912726564,271180036964461581656322210144965107238,101210693160,30506011848043777960028198278012457,337644682622694464507413823329137172013,25962752089563983933311912147689006,36997412993723163165631924591140399,30846685390612606852656,31436873228929464901170,25532906195880575082036,40891873368057206489985558176898613,291120891374724475140513551587831651894,30846685513757909163575,35569088038618712874552,33208120996354283118137,32617789144004418969146,33208120860014841273915,37340263730857307119164,33208120983160143584829,33207904660844448423486,35569592367010187681343,37340479798086304636480,35569087902279271030337,35569088025424573341250,33207904783989750734403,30846577304221549960772,32322425044052719803975,34683608285487542410825,4714346501600092891179362197066,25532834120694351109707,25533122368662688865868,29665913599521821662799,33798056470364287508048,2177940749988112413645503076523699211869779,2177940749988112413646683830274003208511060,265865153113343558693827989165887200853,319035490681676628510045789747369582167,329668097554835392830926574128340770393,265862394725460220944642957305797254746,38944732330706457668276424519818847,337644682622688421649203181259380596321,303084186616800300898057299273850658402,41216362206313673724240839773363811,36997412993724048717539388296896100,265862394725460220944642825349101002341,40242836246231618824566134962495078,329669314529122175530332284175172345447,329668097554835391945482858590282292840,265862394725460219911625157221366111849,19148843016443869053687161038675562,303083537579696611559932339797715689067,1481023850501630978185743650274614725320300,10170375857000772697545489007246954660583022190,45434895405768104620070319380078191,337644682622688419878315750183263641201,329669314529122172874001137560996912755,2548202530643225197354451471632005702721140,40242836246227044068126224663813749,319035490681676628509307166423131987576,303084186616814806974820963500683796090,36673023200336669751432079271698043,2706085567765806937787731991388655788236412,766335836433808616186208505792775893294391925796249213,233954513109760473243821999560589942398,2177967334548028111962961260883252571905663,319034273459790959834652666715211144833,36997412994931203487450418257698435,319035490681695972651595413098894827140,303083537579692983010721373705619480197,303082807254490927555939795673675308678,40242766921589124758391021220961927,38944732330706458010655569989901960,102821305993,324351753429644611130101180045454384778,319035247253147302251412188752366902923,337644682622688423272246417401647570572,908408510449643334136139104302980209035766980789348142884040842893,372866709145504501331249870987651030671,61388778417533842626835261334284945207377304755857,36348613616830967416990247798218386,4437010450491282843585693621907,30506011848043778176238358954811029,30506011848043778176238361639624342,329668097495384043224927410525336870551,40242806535669791468595893162778264,30830500683885788332490530710003353,3724019843740301385481531465370,26936278024267008336379222115622555,30830500683885788332508126117273246,3169272794910591327533938548384,1643315738047225945515640153126960071086684966662807201,957917871879315626062822910633974637382914666137919138,194387434737612861030036070161658319362414793203364,271179956122074826550266030353585807013,271179956122054274811332581657615802022,20874875131029300816727671326792837280591093415,40242687687381390649757184340434601,329669314529122168299154502512848510635,4516285765835365080527230213805,28558900526089675536219130575756975,29856974723800044570458016686972592,38944762046103104012139896580644529,303082807244580152652856706443244052147,40242806535669791468611287131791028,25962742186043669650285107191520949,3724019843887875384255261187766,26611551483382469574447648922148535,25962722369331634455210688206872248,303084186616800299864030824829584776889,2177940749988112413645503184742046965014204,303082807254483672966833501668752596671,40242766921583958967374465425055426,303082807254483672966833497270706085571,12359349148265372008060918864127908967869342491816001707719,33103358707245695955364507380621000,40242766921588976751985115715247818,4991683760158784831759117426380,957917871879315626729303276458142297520619491906821837,41216362206315444395499133776535247,138253991913213185178547718289151762130,11062487347334487942603347811156493484757688019,28558870808275177769400370908372692,757360023860510168089579859809052980194415648904421077,2373964665282911193225364101751031268515547,17850580627670784019371763130015452,2337482280554747354984036802269,2337496788550026446072191753950,2337496787664582730534133276383,2337496788550134532463248645856,168164624139949414139414454985749536481,2337502833917084354158994759394,175400535984487510605502791084166538251583221243619,17850580620416196084015860346887908,2505848170378668872755913006821,20528027062451702244878707438755558,20527908220208668718135265504894695,167352464700290156594965065758757436942865790508776,1370951390824673515656775981644890889715372583767088873,2337496788402452493482515341034,167352598515650383520173945803895060270851409157867,19554421889920217617165332783931116,19148773691802555110586853605613293,21410000446362891865177235560117581748768448238,4922359109693563200872616730351,766335835630845661470992131706669635581174260016193268,19148773691795766096273781121720054,20122537347257945199905438701461240,13658306728175888440451684103284810846951407529731690176249,40891873363220765215667701577129722,1520660311892185421788682554043998296819376446612545276,44218158821611262736342963207118589,36429624379151879446610879682551551,18256278336133659118347871094152961,1676351158447707021379429871965142916111817388424503042,200237143482908529048974384255157272050238021541636,337644682622659405658518898293504319239,1393942807270115928941530403698914733170441,2373971310124390039708249346681830655827723,15220692190342092753846846732249496399730863330719078021509252984241772194964248441437327138070292,923175466405729156327020319475632611499548041243290040655885737754,291120647708510662520489239448689254172,2373971310124390039708249346692825772105501,30506001937269170889530869017255710,87990549363443588043315068865755395761305804791446375331438371,2221506862812799948659614123184756757929766,10004945107957903437590184418337143303844050243884033646377,138853182630759479176638239588758405814068258971434,688508681012107687256783789454078533125814532312768299,291120647708517916223070978194240380716,30506011848043777960028201499139886,29856945022911246256150563133103920,24978152348558735113423779307128925251919519537,1383004394292594372637494593432637696275082399397289779,37484250236870208234870812166037303,11419359170177009375143014542651196351712763705,37808838138142049045307160898674490,150885228102207156482906656400770441020,1393964076459769102956566077935074203508542,170160007765086287672575442036093198144,2297891170954439507351533887299,18256278336133068678422324312645445,1393961418003945892970163009980745885785927,2337496788401443546426616946504,30506011848043778176170189234282314,1393961418003945913521901943429441855790924,3308021213146746176318850146125,30506011848044368562052540487343963,364889393821759552590104682722883116893,7401176769384493957092832776606066115927261680019764987993671594516320,2945629069579095906855446037478270457978721,167499928754838755050949580065713987428,459605074305617124951858363367999867070968674460140027451715465724028143640428,38944762012251409959220845788897133,3723877190198438932068793884526,17363525407934428845555467163049840,19554154459808751045490203254071165,156866997591025784887606959978268172158,4050803381822042048363567357824,28272802091830200608572237516802210341353831429301123251953264295882104721,3723877190198438969452727541650,111694650957116006356741573428511924901310845115220704864346005,36601366909707159379865,789893615441571526540242964508696466457332862835293775785630474149,38944762031595994212790944479879078,38944762012252443265240331392655271,96422560514633731438163769458496299876984469618703693676912557,164064755065876165766170552690764055188991575170995,319034273459787330105120280490183073716,304684727318199735325859766,38944454997077333360948881503821751,299849024616298727953702843,319032975355870599116692944390156033980,36347989615260735199092076455141310,271179956003212031039557772901821980607,1393950783611755228463360477502167948304322,1393950783611824577284814720853102765383620,319700104471595153943091194796018606023,338309296412583976163744493639943430089,6277823170604035631597923543973270124524035808443786436554,18256278336133068786508715369537484,1393961417030271395795740603273219605635022,170157979098273340065056150185992363984,1393964076459937483353647823101156454408146,170160737486172396063055233063922016212,149555026204089692279617155246125064150,1393961417435949322606314791787679911092184,297767842154855974751142071091638738905,122494585452763985485646726234783593149372257716970121083402985389749812762958571482160312954080305151]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 85271344066329927480478841973762284989774864124981423217354800843382761142893114656508500184465845286486073065818473910614146379386890675812379280742612521044017075653973838893814277806507568637064984473347808419744542770166853035886753030638076250221562649867816382132022698667840458404797007148015750056506962070466429198476969838463209946584328627255499818915487754237818289258437699791349188592480150071658076958057817819785008935937401596998596309127888792673628767465744834333746381137958424552579811468064647781795304942012636272456505892840097252064119888956626031743002140913908012970818206348189702789275652420512026913481292697412617753468826518459136329968481578187294646777475951932642091666760420960536787038993513071176494361664771055946842274463154197211551605600109465029237142536982257905191176401876519415818449794803764917052027972131155813934581074708570843775109279542474900645659033401411006326052758254717125816182808477842020234701782640239978052781145178879440623942144461464655638312798998084357211674463577334560096360436259239209094571469950887969644434108867675236102591586780501434576404006618071171368767206578169948575768195521752661637943207799437137239554643126411268447770374524910034092292364074850791409436013914820268823035456281734139838560071611333062776909770314346479432760692526422005491313092400032233984394223748621218747774133333733769701946931823501957447677932340046673630604890026344180235708766232029441140353650490838406751303881638100301766973897110600996580510322143724517475766832240808587414703613426030613387593716144323165569618351042972969844353737519229429616760084153504550023947339452882260976077536771778725256533880630017186388035261544327827913970914097956029461209746494264767647819587872517226892954710224375522765578438985094751803926453466061393184080225627549447584904177408482451628383641254227402936877658494897169496112171229818994809289098682419897191622191328694615091336685405874658073075032210296428191875884346327024869652177005173843428036618508693011365966154831899927255394080162922121192004001248770809491526168840403301648695161386290148192452557999985796459171134721218169082070321852168393847045823011276968471434310620978488074602565481030783728535359244997728881094059223465834680684735046675425963571904401728324264452891004670773602902598123895407399753473169841335168983994721655894817000683931549828644388417118322953080337422653238049376192856541042064282224400591154410002572824854956848420414311381510173114901564286693623151852050338415601624339114785475876194249678730405360323951635455965394266719088728195059037630149632506603850507483404962577236740847589752896846681108575559068594537034601250718966810458787873935184217844498025574778678393250518488584198884857049902332610120835287905529637843710052929864570096996188826889191650131223541918319028662588959999979075984038452079345529948428664420397018810408425338833891063237670939143904325724314926044257567746204429679980899031147787462765847131993384242040459594586317178136505394798842851692546417262513670631021532995973062487641621885639965820866633549448232186913862998188611398691619912275692124315109950431863291199254997991647204749643052770429638344660041445175612387107066753522714595109035592918844473433476376194982688401532809687803749823599149851438370929549160062787815148865889836726498431109840388708779721719669658087868088113390828976388921085420870200476867876302499366237996669118703953591621167717204090826492651023912733109866268898277142879472172101928796301419872596369546508058002330005598453931556757171935863688650011016024363173045194823069668902201142601293521713584104829158354336245510491695600558478880120757565719598273835518393432292572437000676302610264991659714055227200734246629503640803757620119153215175836991822101755965254219088179700389571069249610209290155419198849642225435942384099108089861869449666744511897112)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [30506001937267399659799836700090428,652581316120282043378655858684080940340876841853755454,1393946130583682472150159805107421611401280,18256278311954552340278507449098407,37970849813664483375029323817427162,4753999269073784573876480516332,2983742023496489556683610820526993813643502,170155788528709076630406241710032658671,15239491554430098944180446413486180313027307456868813750501048647646402707718462873840,164064755065878159770423506893786774291160005976306,2515525451206911432860521474698212775928051,364228999129560476854984011798878462196,15239491525480088904935345073961979397242846882892310013953252807316582773144158314741,75275987893795446816528424480656991790483620077816,303082807254483672967139746443413790969,2693930422687587763454357315834,337644439114893452634860950338421760254,40242806535670381890522439967318271,6039735675043121258177237581257567863383022990802980810218112026943747,319700104679563041374173174479945572614,200600065679593010927202167129755832017164993929479,412537259561005863383595705728237746128033894265334723566076855390532293730573,11062367537364868563430708878168213190034956567,36749247195018736312601,1679326774710697276508292871095224298177278176800645402,25962742176372263093368073793872155,1377628529330326676726787055228661432885534,903463961106505609996639076165794573021610428796602204403614195999,3383846871417929376731547989073461986947953190323170734819650696225058,2003697564956704377543107698961644345925924,197232257127472558817775539484910042702319708601061980294543709194877990969639,20874826114417728252169942126003682382604509480,167499523265169505050166712571772412202,167499036318967079562135446008051114287,886037202002653917893194990393564453698422566352888115,1267729188228734577747379724596,168813832484144556087265447561451930452480947233085,319032975336047842452453855413989384511,3383883082963336785775746633774233478930655267124287619742871542931776,10036538689453750329834217943390246419464560961,1400956020286597831567761890214822185020915479753630099,124843189705202232001268258420903917132278773803409244661703487364000755362721827226427857,175755206905435242331559071911362527409238939640274,29938936276057447385418354583806421,20122200598548612579011507085124074,1075146656427601923072297395757476857324158049641953336687727522510858526827247056987174153485623841366527]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 204177859381174085520451767603007601252391084995790330033240818164734830247381548718514654692100188015164142448248527677439203051971405058073804779837822951031052277279138915384847246253956322888065346171321188154623140997081508496615067735740153658230329230806231752030697118643162534752929044212538105928037379072788477121671324521581154255971374419425056771721781748753579763031762294828855466809575991710603231501669202388193882340505640222069371408296783891792220334330494368802130193092785622414484769079612651386358181337638011526047211188783774823602722319825580713446433496120122822349449873931233532031666168138917232702899561266972193944276715477259606694202699121969644656318179738469713724737548234122342413507230107811245347583925163380493538537744437757938429626543819519573818495076083700777309162692376106523423711665254435767899646330090430362358635151765465186483880305141121194285795037000476991092603548161614620974045606056357380565559565529001407928430238056867380674600657431353367721117502765484606936474814415857633027264531773894373456431936739558081874341521050691915272451395995646473199157474227282176039759568095332763357221477815894206312166651003740960336352109873953090369804419424740137503979513320900636428313067648076383975018809723477272079967902929544395294045478893717874059736514915928513960113712730221329225247503195515045134333823845775550607092949895037595144801365253484046782479135821947140897442715323662906183055321861772228325284735061831598591877630902969322763257379600081931918793694950465142734115790668687369206807536817656734815235673759584556305010358320695818441340675869958296714689929493314287006368199673706217590533504106782422436575996715696562515750267994177519313773279870076493366385223849430331244412428218768490097592658369976968667997372905996704255522491882562076021263421612152872172201314192606853025294827878218453971986142593979084594314748820706468104915193321659712661384758158663844756937643807764083599774572470557742341318923430003830307963805052729133448079789832003054362540472846363019868335839808404586345297000152795295048945314764277193373218805840355249446519298608060245758793829578463100496985174309419273054322924007579459550295684094359724979361152192481608412466934176279413787756345910273089800493512181653635952070510990745025682648468109338080253050925690432773528958459298682842373904897021487322114046764062879449553722704024988202138202712356361984034696091319012091707222654606374982311418022932779128048151149417473657561506851424653167657205119583493303230891491626853214994217348412310421119979802933728322859563804054618551531415371164217693062426665057966237223396648394140053767541297262980468899745762206556514669917631274338908404213502361473404415249067471629236991419911262156332927644539789116062564747624250867583417239278809344885794891221296490957392149019112193785098360815979882828863336734181947977757350790206267503311581015207650501377738866753895231151828795147891715727172700983541406077760049865314263005692972582043283135383543825264627761681540588654117859904165140560599189667844050694877629310325759000)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [370207522650437814187655836135850779179,10005052861550576072360632763586792032583479489544934531641,754364310433310894367804280153960951422227940547076679,1022704966155457393101238675713988708850751452618149826432031554085572711591017427684733067873,39025822326019093788656047695176292,124841914813875087067253915073369912520006237082015095112763629721617395468374374132851324,11230806851218951883174861195108452367393095406658886673029,204715716161567328730473668216618263175,766335836255375443310293401360292633074156694531580552,61330135123175799267846982338581412664465660723703935004989792309300755729780080042719210351934029461912044315325,202922755629625703625850382918335125163549027298371825240152051292452740199426810733765312,38782482925964454350436335895683779,21410000446362810735540029879471673371051795169,1034939119228332536938425711436618194319513188588674238287535797751098776527706285163795292903,1532670932392519310909258068213739769268692940090876648,12555640278159518194968642094876280832049114029958831383275,285800165773683075890510620397005120237,1350400622172083952077447678711702598820691,26472050623984938860354209437647040511694798543642675286460504971228558433733738865503,1305097952986920271863353293975010547155828300413772640,8478221253777267346898343635036123943538334324555584142775082538766079876985251491779701628838757,1236055111683270488197654453512067244204903,156867159731382988894083399462509192041,2912026414790657688407721342537546592627320769504673687058136232665967,249905249059177049409253694741084382064,9411632335020900025727687879402355,28272802091830200608584210138215225098059755985713574927015951535937528695,1393956765137964052431169055688251681645450,526612886564465603262761655483900257826063390524244210145156506513,568963797081648120674641764828904876814079149335944843180174225701190320076658512433874194099814931735463,330333928368538962083078478170904175530,74560173143320878968454456719659261525884576300500188005370249461960341281748108428538793693591609768728075019192,303082807254493344373696663476811441081,2332311860402183987654700029127803820306022517459191861933923172099005,48102776328259861204172613156512315941741806616378371310973057997962550554507050376324993262327641568880523518954,69453588510943374105791231058215927345466034786759342374520938615970593396663391250997344747930100720,5871929900768762819066140399445892038995294595504137539459479914030351244485598022011219838368000295874175999]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 121125427893881341157518000120338836145359902245451762940832505719315415124529362462687570430991330835625322391158007823914632345878707161107272849455668868700564316675695718443023350336572484100774672020270357116807718223427540197711365102632420933639994305811614458799547949784109056840970445471399958163735770465913317054163962757507866753679868136845420406067025862441120184106115042881803726723548095303041236301919083921095318063761977429515178871731008129582420400490005365024596097665926400237377766367298968006722834294788398289514646792474280931754148512664909417620741713995665042283546710395787410594132970394726449349299850891175843985043370438754266937086184865442728143274969084276959309361156375747681998215445292817830742108703749657895216233294998391944910068655540129188858539467158843768939513906073073269918660416918007251193622797936138222934885508087052948969325287804414718684901415721854354070602281761140203612790752628111430064022564961832579615207473867506799874013653274601159277625268269301827496472348921400541485650340017752171062878043474710685564404102825649978870955011121510091266789623783422509423661140905654305004306237116957637145288004562269934209435979022470223207625558702616483937060472612331891589773934898868457947361904148187623134441361186339840363255208070869288685682376021348045732362666469031881849866147365076371530938816422125743557376045164113265991361101348508050807897205286316907834592230482202929907200971260362503993335431492844445654829190429863281894802661011766868703208006419151788556234922929675129483356566131175713270448804372531985065658453519564229334021485438182594208159319377908664296207261462400629794337693250707617030614252138116437406972319951626382533945722240407768239052306045088070544278472200838606980895766829447958539651127834915136704578348686105775515344250440439145883482268693550763309493376660667730222463529865153904785505021923060637994742271185884885767520095213984583910739849927818808803780698249958204960436430348800055721543098623308787236571536588476839741419629528610851485190229826795326140421623127392627313173878038199815052343603401828575423757583372627511033545425931676747764384212671507563077299425379197497644947891936792008378262674785663637822604184619774065219698907045301433865463382729833538324790110298864470850250981133382760025476019171570231994839065448616158875796062001079676915087210361794083400592100009491502318230770813402108907640389026478976528487717622701359471447654976404528955181752731583802959264573262238234384738779211663051598588248926154051783375499633602014518383519302294166757726178384110973354661766232269060772337048994743575393725021647021583960180765745664745446199272438514097960345178428452749589897479504161001174693114976662591304577042235973069855975895474690954874917987598431984861002367985755839016086207558241276232819716485512657494271363824660891702976938171322896638180674204179949357723356490058752510271911587311179755493255775025392)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [329669314529122175530314269776662864910,5796781854628800291057055425270658161319552609605446967527858810496028,4050774360518389174611678438634,47487223466561369478390227343802564073237520184009989521755579102368736550,1034939117892732830431926713261245598576495739209248937513937973019318335203188737126590162263,1487674217618180654248442535348423026981105773314680179,1312243798051051477638320682212213301814701,271179956003210821818590253090073224655,696982703249530632379302564494452538516946,568963797281905065373468530133508038602044885474080178483988532237501329993750233103121979024356277331455]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 26594128815202968491865906211644730968725231983501980836966809046499132189478139427366275799844227194510891837811752852223264044792065227687920704237462800834728290643171186103249211697035875177991055800391768508444542067240105572731272838742906264292624483098834901206682717744033590993192909488563578894220960737008288976455185777157180607013998536722687783445038993818290980479602414449276625616988310141048217873562443016626255427242971571741341485887735184605736342263817228287304441736317739654868827912782166876665020274857619715888692523843695528046293647513897445254209486410232495561631658691475470862351520513345440511774968851313901113386137262252154385834215581936784466457169476941212628380241954867146797381807966756600538369826603047025961484058300700141192702701307651640755707541893160053748370231485900445944396353770764206341154903323838546468319516214559169912883640744371709861900955340324284364604460411197136848666796459317443616351491460880306797318912077305014416583878996847872977891551498173857227094531498812109312294324635761473989965407045000089957752184076783194476880241121149970445771909620348556142299680876686392394132599272289197046330427422607436514082553637414371279573083813020958757074467179464741344363936686019396924650929944975597138742772633731056435233227881939643249463556916553490129823585966482513476919351915548620526670376516732879919975683982323196977970849251890259022883416770531867109822873502943519079024679024168714826675141379170146738646587579822763132920118895323420678857635118358201437838012206516459663889309299419363979964358880157111616014268539023710318481204761211444635739136016092118918418895664041068393972711088676640150860812366582047017832285955965359911132965459826422268649769883064959403561211258767283262018630760093153209379501164530657026419786591543158612876818959215096495385530830613008314805813435331478610772486196175082114282493160070583375250656305053977076890878155104453696517832472324591954942660079938589816819313398337278437898678007942693870418468838020968414744158880645666526939957439025199842281446512447827575262138676404684808812598568181481239148584091936192737890077615971364739156128938745099339096158452290574956932104799372967250807388637083445038857132966949409678542304071664266822586885268767695999828803633608580901100213670991743905456004165131323679926292874696985787742049940314011673422520328579398397571187847730576263256260437377152640793434925582580322179231655628357836548221913383110982110582222869907480701802339190274530663388046268673313200703254270673679254352381426548682569233975521650074316148330721150213299155964111554523944645656140991710363063118932246183715114868430339703660735558381506083551129875725681565047481332049874860758338885438256877731750328660165921840879566815965985295860574467154925591780)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [33103031854804450847416890883319324,126335341539640238089834803864898144357477639981442448287490949242031335103793848081557236,2248360270018290800717692249847,82219324944005122702001919436882086824392788649721,319035247015451933343945585107155920634,2613613838774337763069360065053523897329404,30506011848043777960023798083987204,1436808115703071458005745181532362136963651424433579783,24849266278017894510265382077842500883300753448135383794693312387436095257,673540708157214013079632609303976355895014729143920413,111665537438054549007984188400857622303,591068275478398213195758433226533858979550047747010069398639997989947077047376097773355848884051485698595399445620516,1225160093847763387821367844063146607748903,4842031312869344840761991579264793867598758480709849514230486477503233921884596217092336482728459860005290350333866911538,126335341539640238089834803864898144357477639981442446957370299617319637704694296494581556,1165264413634257262711512274554154383943477,11770239292735098172728945991197003846673093949913727346494,330785388707766646738936354916856074617641457253419906825917572972,146526869075342633080952147067429276016369205290867,33103031852386599208192030580418421,2177940751367316266693816665352112299321266,72151889094237849622189793889359122499244539037499636618082575182257500225852732180459531049157366189933860071353,1075146929833856964441678085903911469425735305912720160980233910810563159478966655047204578463959643957199,25962682755250377268998695906453456,18255951471602712281840619870496727,2562385144524213025061990801573003627320354210803122045360781125563316046728478616751475559569263677668559980665814231037,8965879699347529449036563700048168028507482111]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 145114412507658605891286293914118120786207867547838779407149024756341317798984022420503123785690458659891015073527717059036075318151879751475606551772743835689910111675688313898218044795898430967930063509155117004852392179764693781663813258201929794076411705635168107466471173337418714431622639447561082469070126688380828115599203461673994672126292966523906920080764284995317236702601601695917425802850604076863830160798190706316654053087516150945566548161460158263876630262748044691143689499688027176983406025173092454223738645142336561398879910403458168046798173738666856844245589868206434325228748778227184222415337037496539408787810551536883227877748454645100222592500063018571746487272668370367777154997346020463711934913251330217515741422670761704315558843323183436295869488526159002287261873249487638285583032343615415014698055084214180440607322644088681677680714682299748475838495437457326972599594616476496226776746853289163612920184563580770393428783289463397217397746481883188522240110638915896640476427223789039114438426962016460672657701064677626599637416502279432737824538160377565050872781768341760102602780311135657557759200851155825396456813546316951802331819853617399710734379125592292867079940124451898328797025689289627901440213320748322773121846669692839062064121454233155360701430961140143545855351236990306151362156677722419607594522829976947044540366059482483336419242177354704909023380232004201009481731805690845914874554035117152511677237787676713762831064723193033479402393919059250503083963548097418857501187155973410307022028014709458976616731641255969564086895457948666081460290497828757355327766454332511601934848041957647923067028968404464008015810585211565825899426680922905888681194245935340522482597544495510639033727693805110387285034922898609523278024238355898588883663197573687840684232258223898954490138775200775989488325252304457363434812905741498670112790158809358970048824992145172348377483704987690479702061639620551375158846187109777634275782259807266050686930625591043672784101812280573740338878100624394591274592004751520590901951813222931282752128316218773183383861209517019397849565270054809079095233931327456843257278891354462632108118700658891963837221195643542137237433883793600711610863032147642619136008506140997065993546558999066867172953723596451644919919789054139783689097394676839235064197324052985284689635263894791413696101716456101685101770028212146543405115708746027766716726408275744479774551673628733928993679505914963914672284886125785870761143863853479519319133149583041839821049163305053350371592727816179740521744170833599539960547626987974888693420548041751723559046519864769276570263218348812676940745069910549293973965539916436676516448109211214359260910575466448692997306289647354936998244697775672360020919911927007027191750667895699848015061121054664551976964422669661)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [957917871879315626064202500735195540386920510324484534,126335341539640238089834803864898144357477639981442454269016930274152763170925619343108585,126335341539640238089834803864898291483043912250713295978299871024083500434869741787654651,126335341539640238089834803864898144357477639981442446957370299617319637704694296494582269,17841946532858053773660663767771633395960392191]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2121235599179117954670392121233833987665937549894437369458966929522578195139071365914229606879563485370337857467297467220343210796861729646583798905497946123232637981259996297683304738031474100286280165920519774784498734661783968535456312177454858543110020651599195355387401648831234028282941066640105356327246768459127146674366816792372659307293321933611517441078045909597977121635654539796197969453870827925323590295905406540675455870325704554494946806769710777611960976436132917120226452306255472321917124174359952440218059387360014443081128132714103576308690578701827298484289960359875040478767165378564037774136495089887641443039111977671517271053008201573713186084493936557910719537586403600669351266097490692265003497672024424079915932463796146032733600681897276261528042430911886348113161812872526453055189188445739479753594892023764893074138942427572763660737220314643311891581207012399336915371058126935853544873244198751503212622419403304556120996567425535838789716299928664876184851507312075450988505778476016841085896657309328543127085729362060318158705583763650253169161175892934574811770307860181697404187845619559380796163385195176067540153281298593462318365442639240868328278016865471085758185249231643415895744055190648521255249980598485027557417508854818684777639329642725454559907587961292059191607944230072580559808164218712599858991480854972754748787541352661924349905704118587481443397856003218382081130118384843215905949430465771048273872293106024025981934341053785187794998528116404197379511545546823601464263310773093991086758425046203691888251679372326085446004760155816375179511838132719477218366415145895051778870918815199907137810822456897447227790993693769985469201152168624217719453773116144721406801895649633561950478073634653469240636396977910234896318196403248033101420211025988970854060493156302059426564332055591854073185267701442493161312099108724359806904309320114130757305419115726459460483297282721843635334372297550740156089876036706063512208528758785352450717371139165150843614459529434747767051861644659647639929929393605417658342049518327807249475783038821885759429013204596014517222649337245649548688448326188820451144731030020530337250430625733659975810134767841255074251828627514662760118067350901308852941938499711416722883896414440216341958799314623484084980664285663750919288759588580767524514060314689727250987845153723769084331005451669714398723275399505600236197328855668446499505179395603287117232220249190793484995985888247093383323470645592893339572014509620582124753696579613025551904566706838718093424509636645096522911853922957525403988194234638085390173294940337710500588054267172492011951349141165124104352816770290252814032327166474930616324006311127533162775592962416764058725855519307432538045440808221884869573844682959937716704438875090885298193239518445599054)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1132574708316795968929658889488231364569605,15421794621538115001200537581164324262387407224297173700850866652504838586998815042056,1377625206584697282745656124770646485477898,310727142806984033635150348,66263118932471215401488,227086119490811309704682218508204446491259965727704422636853298333772196981287,13757021001957866378326100066307356415713804786144266267181,137396854330707343444075411870747594452198918990437,2337482271403306670638255155830,127620492594212726163245535252710435487,28337225582264580811428,1860289492746028223604591344874918344343563557456743876270973105228663478814878373,30587775367369972208587614129760936,11419293808045283583690019527734396350993378006,19797880099580583540143125543136000,4061485376179576703521058979510705212266738334702699959592199326718628524903213845,89997897851598753604163306962442948911586970863871500351384468,8478221253776478137660876932601072785568305158705229005081005073290592583499977296503813034847150,41216391921710319635653171937389487,8478221253775810152549328043710384540152474100216359430868320752972378517526670155234144745008048,136647977905,3486190284213278529707221986226,18418537597247869988723923753774005,10385792183278427856917033696996278,127620492594212726163191481059917736888,148889113616948763062030858734615407546,19473014841702500154664995919539133,20446887501169835158788653668379583,19148773677288656260898231025249216,28640664045419411847888678006303682,329669071140206928168818579430584200133,4526201378212145744371182021576,3262538640996700573072817827945258346393274619135890658479470667213769,2703893177414832305747809315788,136926062239201890303177314530290052045,568964344695332603041869476796940532410380216219251092629500440969965480679889663923345926679040408792034,416363076250065176276553909283798767834879005377808995412410477549,94535416946556874623136552372273984234745783084246905982012446059392942183219822179338834549549932177554289179838094259803823000351068498943]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 38680942780805635597947688628720221777273858962631066563748116061780192012232651242699911350246666705220716718683967117981713772359008257349301393568864526401052965033212090761486108372887043900853709731043661782802830180578146855206953014575354000021656139832831392912855095454873838505808651007214151056837237718963750169644378769023654267259070543167582526951096242976589709348291366435684235617388343446116833768448641506763790188979761793239565843377723656377834866173970661447741052751478493555036847206620483107448046791984590859629324377254851320916482871061447887109581645074897815386336480978507520665108518690812628290640485660906945495226487952169102142851753825650444992334483983608639756589347831411621774294784806377485759290452201003615133128037182645860983208056730129497018604020059447540312002312566332569448694298134736885200611564503360830647348802060556750778560803629985989741900379836653054515864055052827316284419457379540752919936839623271037635691930263157646336631870153725419491330788349257389689133406350083059922879618009960423104745778526040664645263902607378546688474194065242954827264474402225919269543330680608973356733508294317446038798438912318372085396201428534348442901077827316542684649789763131879024818173656435471043666137467037489690380562271676235270788758697630295497332374888246084030857797641488969757110766429109069623945202835848841352384341426121122931317214531825071637691965523794109254022682012801743764429989197321294402243048219495504261780113425527438287835303530910026334428519470829278709717430725105611508368517838659487398956298379945745370427766648407561377795463884447679475621109288410878619957476129435648977516858004095376465127928578676433938852744519299399055675963200836632333203437198467780662074889159642501730299334754527632789867335968314083222982088201957811946558167715049810220593844106445754135227109923311748319443716110263723384855807929010032013851440649502170489626349247409071766532348493341586628142641863495904874721675791763595105425596124466704270514871428715548430300998192307746493316305383405675907764743528662229408787650164653158716786814106582161863076716571643378515589461907592316318892935113655314864709350224366566467197632171301016087741889567153943529083938696901554259826826052690284027297994396908400816797256963727144184784622277758990339420565134907677734409883032761727306574735341895996661533595629080405031162100127757932177029568870394387732496572745429136083990371919613761451273088841796212740320440866509967630894718500717993525191247248522671575288606018160740068613842496278774120911631129850121706505129178683736595543490164184255100275987727541797220128687745299454717455867490560590210600464251467684912237061697619390710300206088323664216500977666556808598055626767623162229003038447060039558725435519228089787068259743266295738772434640424424199330860680315502364150272089222840309559770983585333707364800477940931344631230572417092835324937899504047420895379443113376843070323037302100494648956)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [421299992245060051018123843902390928327798136961418860837250640938,171370702031571440908024781136967009096705086434367,8478229413857051775483332228614993876373473051477239916168158526824112233528069389535128722713799,8411471658904678005740770858081426264386924712910586577386581516931037910493315327751246927998152,37970810195953938909756160974925036,69453588510933924964299445112015055965886675253843679855827606978040236930612316447912529875546778924,15578673360394638670127030957255984,1901672973699865201696784264498,19148654835044884864391840709324084,754345308815494158587854797708381748400820957523225911,92807342189007748710077585689725750756316564544994263729483065,1676326311715512355309649873968977877207032602045295932,6309394370839125345018887163113828534194294603188429959954287532027201,88065777753288519842764240022415455139537420397892,1165254440529590815811067881159222723882356,5247803563103999999557884824034729093238472800434162609544,3486192702064917774360881671597,2495977285452462128078141304239,568963797081550330017252108976746251492816317022188688484085428889928877591752284135634103742943243382196,65898505059508038204328399439679444502799407639244432042565948034694531140863873529203236481207119304,34000129600529744146570515530945781514976570629753409894388843668747840810906458566090,4624233050389364907661512254714902963535561532913697145150475933997555501829385031660893680445991687031401962,7549181679203794484948692850271420092318440635605632942505165794782706,18691662984522091661440521518952854740842502381953325233358824060673775124159245824936119882067445,283692178654404235083094815782164104133431331262334887968463651291880939134728830359898084533884378520673596517196729694408165863201767145036670984504163278613825627390036876209663]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1019014593794291076664285414234983335977952677496802889679021446447968832526102534157588480469514367892198012890448386678494511098095022850614336775597903505227254984877707373429942860298412169110828704727945686719160811598451574187311379087343161162093665556668759285545888073842073315582288985871257416735643063842408581742587458157850539920343667217748512216974867051750805215410209984998087660540241228100209404163422726339993384701229701707328178590310296738171577453891128469534034632654395877548937021040681381329615599381899252515513024182751322897628291247990393972825062212437033808346376944453541700850288009945198195061061072495840870894544479313831850076373410160979191139214309304010651413835799555805024524107866912893784830216201417272851646195784225011286173221286025176085265309957213639500855192866250914799012129903075649522197065392586909793156615832655714548369562584194005264620944391606552848743292723204981164571253482845695413101272612819008794413379492304935665304073538384151724007180804058801115506705164335096363490116629435189507197855967135512708055335737314337802808446011008626410406867589523530541992416467186535394923825975586222328487302814328799542386692070916834109417269021049222423511663586174343388221072778774751000247207526296311118051023361329518109191140905213463666630421852322873267358896882770869236921154791790753611339190234003170714126703535160049869434691834825331493665254910376099709993114473591781708451915208884257822094073820010825840770117759490201863793222253547273920517516652748602251008450266756865052591430772179442925742295622676154774745659642471039105682956350047701657918386002850029902104945397678061086243387071845083321964689845904704815370399101211568533841587337686858810996106935278180432095764429299744103908400898304112978349595750691366435088526511603109951944183560251426753727069615673755555855996869377538108168004431990186409208139196929938513255761683218918684085868889451325436985373494258877589075490957511405980924001041924930652372741576691833010656772148828403299442086274463992087484226036150175081622662331109096236171923084608772897668980116737256525955039206127693538363641076236424169844596057726467175452810620848148426232065791384561975950347845960898880318860439442817290272376525070872272939924174847975245477666246700963791223635970069065467801790660913165354277006420990792237568275771305570402880908321852725789588720152177299510595616235561341028002390316039946751678383088786583358648942478439562363875427116183507972260863646632316057056076687959530597346596613498468662459430462499145301615206148707019569177782764154792580761628945824841431857822603802817760725427472955431048515729947409862358764247678429266694757069458223068168594543985482783484299603096554816374619304559323530678731201259629261321919819882584398875397404365719142760947123392)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [8478221253775810152549328043710384540152792871262942539665824700587185106835591169193929101914012,35421351870692626575262,2416733410593332912086616518560,4437068485128946540528741953441,3763488853013203693685460873122,3169277632975053034082530242467,40242836246230733380850596904021925,15239491554428111214264393929854725649414823862550670789934172344543975958045872205734,40242687682541997445961574196555687,11195665625187754118371030811754408379378937769,28558890620151509451813688401571754,3288099322646693184499247099819,4991683760158262372412042162092,38944732321035051381575368764403629,36348613582981044467807019185254318,29856974723800044570442618154561455,3486190284213278512113425330096,168167545084268393155125295984755388338,10794834846150292915297037800674564365531328435,13756302622016330773350780332252819285828127122053290012596,51428221709602057009048320788866080118139421015798198903091125,1679253700565652578519520164907716633543279957078814646,15239491509196605432633399165085375083777108364302958437581067076909539574073406894009,227086119733454121722807661801010063249511225510137895095749564672541525651387,60360160828884158885820,2060145019191591904061881331645,2060145019929749903983484874686,11196226480323051828628045859867456637720178623,28337225423931683942337,63217439649027957234402058319289606629657084997575,38182514079270725037985878817486376167833155641969842120003512562302404787633015257561251719911258961027063197685,1312261743846117388194901756811798238572539,10750222430159257600363794220171329161164075007]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1172204776850740830196129318702453196029367608173283903048532279689872077842041586186017671550190799027585584480137690877304708471881721468199718726043421061351858802622131740248762232891213395614582752184187544097782293803140219026542889489824244420819821761359172847580023769403169963485866608183588100421185350371387214946898191869398366069534258087915116999809637562529420432693246659904312628113516228535867054517424839592989549148156251606404490099208374673040183911904580898463658202282289599248401697672302897044355172908328197631806111561688861661261740424934163451878199335198526494314085251050836023867588523340474749346176640692940351370511226869671158685602509269214681675578251401266486970122710806299496336200985267893087459146195730386846704670903599229675627750366139764061008822062737530087893405420842040999058730005957537060154757407352662066371376047670873616280528716834269866234981956365510970992753060705634303261218354393724246588438761492244980945141218084732438545010069998764075478860478067904963640888909284243963452928097911821520661387704999357669342578115913620203409426633236849929388721405445803578600793952932440650673158411273816254477985363129798756908648630522160128601285419869426402505543599296373631915379308310003127139158372290299407363374879882287612863546803026924953590950992487274922787459680055096254043855586590696480440515175759013665833904530944479342145135365515272223178030225120103033825478784163467800351730863806809123770264920056371088519317177980541572634214077125659089169964582512764517853435365947191652990780602752080398010524912574333409666392778484979857389268177070300946794621853809930488505011493903492273340515868016612159950722674888535863597518809598945825838676255012221135343145691384857001258496421471509051449621812478774758293978867433344731376252608864869057900880484167555134967034322726363210156846389332680760805234164596789625167428318681680622870057403077240190875378358888258074843462996921981387286315656010914718559690186394476520148769254586329509302647232621183899084111424295870112561122314960421828219378252880721660005104821094536165867403344475037730555455465110905145879686994215276351707514389351541843880623689161364887696531935762547991586028759483258932905811743919576734267183477804764885283820653100757751594456986293952650989245150111790100682800047290996766975291177626995154533482882864460605534092418337583813337728401875430788830372467960194645417096412901924333999485832667331458227930044225586383053007693669682217051177791960594508190533439501946483258030981067615512263866714973453488574620360035523456010794175014774225257133667524753219040166837934745121323756866788839799627123043747566542480382805005019493559696401705297968156130450913327705870938888938150461712901003894968261884500362635396247730291337133392911844953109002708937671210826551551809126516186750017574082315529047581984570061328873839271512)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [30506001937269170889530877608210445,271180036964453118732862843232924774583,3486192702064917745769821253820,11419359161535729140109969975728502133705289919,1676260544721728074391595157166590254937294052482658501,3496198979155406643385023738056,25962742186043669560208717403041996,19554471407518985271453898510119118,1377625206665916067359056995667181249966287,271180767438244252285369801768826581201,13266502688049003564606722262290760831247995960821189030099,4753995642296361760984998621396,36997244631460116396829811392295125,3486192702064917774360883245272,26936278010966315509361283783078105,220660610242190475263288186011679863002,36997244631459968714779837960827099,4516285765835347066117178306780,2047372673828326108799360672438552416497887,1263269725669030270859990442574049956180192,991018573960416170035782467046102658560226,2505862676750634485357627420900,3486193907448908474843516645614,3288099321908715335158465966323,8631736314430748218804103170778853844721934746471333736697,1137487099211262991619707323668681674467907830341546235,829421885018176231448334187833915222296103708946266840945214107900,4991680133381271876496947720446,212690516020836410021160787351937495295,110285931878391356582197666577620477168041229813757561658683652,370208253153934669585442274459276390662,220665883638968400831200044745595859210,25962742157029449853411226125119757,28558890615315806281441562759573775,3248459852176353591022632317201,28558890586300258337021977187856658,3169243775968500050368572731669,271179793743935201531046476143653564694,333656836316633305817552518644018426138,2983762630748937618919482424037314317103391,28558900523671824005096066573971748,652578758135544901425318677609042378970193707840155941,30506011840787713978870835596472615,3248480404210452950499029430569,40891804034950016725963358684754218,28558890586300110781083786020925739,26936753373896624423361109497655597,26936753373896624423361113792885039,271180767448148981820602349378037625136,244591987919657472651088181234744340785,41621425985500549017373411233083698,33103358709663842742498945082863923,334985658654321415137498723206645428535,25963197756447100751516811624722746,4912455596463658589289255055680,25963197755239946611986586878259524,26611719851690145459447255248679237,3486193907448782367457418850633,2700641055006645235189246708636377554596171,40891873363220617479585525315318092,372864193572076614010730151807369720142,36348613611995264102502930590773583,289791906708468739755433353964437287252,4991675297235109457012913385814,37484250245332836636204386822893912,27098557114183398131561183423443290,36348464991490261164546344451322204,180786691055414826935007816193742942560,30506001937267399659799839384514913,271182714648602610782129703237834256739,36348613544294680118145767019426148,38944732330706456803552310715855205,30830530399283615249898735058956646,265861908125893097928629742072809140584,923238337881230717974914504081861500461024103212153325187613864297,112691631100516811390105610326378909613065896205696038297153898,40891873368057206435948964282642796,109485920276946245064646931490441543803581073763575958549934446,28558900526089675608296528441422191,3268310416200443119517873320305,4575714141275981034693186761076,2177973983284185192088931761632634967273845,2177973983284185192088931905767614252429686,30506001937267399659755852475969911,3723877190198438901274415640952,40242766921589124326005875112587642,168166895938199380744525814365227364734,4068696123096243247032124261232866931395616791329499222751110589355383952761270656,93547390294867470473851696932787633774436465389953,185631939644418413812698728752427894909058838606210,37930847710032398233987,923208408660174353213196658663347594334015950384969319917650719111,3288098111949878052395382518154,112691631079557781695289592481815174828547898591693382760280459,29856974733472189105285956805898637,3248480405686282557185776169358,13630809287473538148094316013433231,13630809298354608466457516122059152,13630977667871357835091935800897937,13630809286264612328479686838727058,13630809283846317967368470204559764,111663589851351532923123576310046699925,111663589851363623361983411908359270806,111664969055216670494908551014881210775,111663508979205855856342450098263044504,116927847959074341751242868270541599765703086584217,40891804034951788063798386862338461,13630502289224865692149346239885727,244588255926579839800754947546651472288,1652385454598776658051318198475930470178459816248848803,28485177951590149632420,957872930480737013610871811889901482612933806438756774,11062503686205093290140650945922930095686758823,102051551792165944262230071509752554870603486257693726406717869,13631413500143965196026425134133679,364228835949253840413778238286907158960,2373951369351664029293851857590384727798193,35569592367023072588210,4437082994599965177304870334900,28558900526093807769041031928394165,111663589851363623361983411909969949111,15165884347578200970689756589539178204090708409,20528185524822097741389988782256570,3169277632975053031883506987452,291120647708510662520543302435427004861,40891843652659822492663888360485311,11330123517623202208156931598945993977303740864,38944762046103104066183100967596482,40891883266741374988945834997723587,3486192698522926706437427048901,40242766921589124632250649773781446,4991683760158784794366862733767,12359349206360820453414006591137123539552439241546044027343,40242836246231619959596417774170576,18255882127613418893479757279244753,37930559479656246522322,2109692846564936687389403361747,180786690857339584503274569742009250260,1257893372778368798768207868376,38944613459447137696776123197272537,1034939117892362270416074623401059915269878492933429249082218317599239450213606562237520130522,36750328120520745791963,4991683760158766782167377424860,319034273459787332318729569348214174173,33208120787447073845726,30506001937267399876005604162712031,28558890615315806407566554200060384,32617680861900292338145,15239491525480088904935345073962018309724119294930138749166095519809244183461179273698,615367151578385484010336739,15239491554428111214264393929854764561896096258249629650025647025099343676306517766628,1034939117892554950262369145960740300311620223542839665486550866770896619486766500145742852581,126335341539595003712899734301887196649305108197060601999300533731542674416677120894939622,265862475835275876230610102189967290855,22068687848796335998934887491547624,32454242323406195967356131177148905,32453905606135280750779057419334122,4912451969686253841373817516523,22068687872975442687037827812274668,22068687848796336359231651895161325,244591987909753952336805178619580559854,22068687852419423874728468601385455,32453915510862602157996980765733360,32453915510862602194034573877719537,22068687852419423874728469138387442,32453598578867075655665925619200499,265862394982954168886372883371299189236,265862476172013705378392544385272656373,22068687851210498055113839426679286,265865153450081387399248793392632050167,180786691055414826935007816194279617016,265861907957533253618979808002338992633,265863855068855204179034262163801256442,1366734840804053956537292051786639048028667,289791906470745566143690815281185599996,265862394982954168886012595401109549565,32453915510861569176366446142829054,9078979841781760212449258325843997546976764098508707701524009051562003363456993095033228810629631]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 18788707297451127240590428234480111540979225911640540735998845245836883436422777773186440126938667855580982413235228926423700423906374681514887219663150270471573828238908829112520390013083529738507245798027274135310777220829578816975111514113476606889141291696987724889033470030054745018874006948059779795523593104805046207429824439405778213587835535562714527066188317089966906870065348351957485434650634580823610630272139167554841210437830080763958251750999377635357219173798504293721018487777718912904092095849590104536332552002873287542487978083510193920429454801658081839125690790716381418291846627520706214308695509944276848828763929411565718322897843726730703941149302334408107274664605049794102543804843800123899758058394059154719690910090533839526557386328471329397746678487148284923221960533122286220049749399542754710920622805184913150810679687730859812854690397537408254190468427715794424348095247768817135413024762583307162495761331042047621105810473176523528726883116978631989569482351720004753810843795561886844988001474886031246540071246851320513818029217984973643093893958557080212967445354679700160945430537974638797918197637295032509332501841786339260238811827691363450996366887000740630125788214161074000134676862834709282500766913857668510298424296887164579852111873915313531523699664769188483751243984349082339800093699067287678790370673776298949886306756361767572316717361144503295135977784028283484642628537117034331768072186619817778750469761848736133697168067346928681821718088318682545320109098961498217693006909084569255890517024308713633317145600519458128261130493216903326986453895078483678542172714153958043951849742132166580114227634261317254346059148257362952451315717011853150712775411226227310910495500624915282941430447675639429526428166036567764859854534368963813498072845853705194431223042111811644305912805349975801795242157127063325542058785655721631794286553334514286790068838631454382642350293289192562969738894909459686937741595115265646886704027849764487887819119606324620835560298045272774866093986720123718716203347881159208970072530680011496749246379717813717924708143212633440930736164320021277188052831710799933475552329750574225945407354072357489039673511628101685749701140882907486451083484205559979744264915044602958854056102361231707010876332786605720592109172352522593609721516452823366786899006502564750075846719884461930614407048849765211880572726414505062246963212635974868252292859853408153773621558489635362698533219774701545799644036485495203354543941224671705123952418798052915428515049956703145435081140440229251603178286993196012908949001468365801931108348548542415369022533033584625747850127299350422941410063423290490349527897950831187971297526177431465379011858402742085782454717174195877711289007105978592797586623165984221397954959543518486041245813654404823760805496487950746427031537961517215481746763083103571559392709768185226108495318172173896177879346984760564417767748493796237450504856910515432140672350439589056510450238189624400615811819571289469911293226543761595435555389835677545262623781416771637927354193190955198591771959697117714420507662128505369930889121628736682853882057041551545802394677019095767674565313623845888574225438682336679047071762756819979981491126611698646025532065747283891015226810615842881221066492687989582328470700988247115069976416414323805182699391745171863049328673296075838963731226448512422297705609978554614240932128187639734635340892560266127210885339625846171317352487407492216249398364542525188323816878400378994714545375085434177010079761539421696232137739382139864411360816994995755164582738988862163949704999638986242201965121110576)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [289791419692917496797961727574533386756,3486192702064917774358735532549,40891804034951344621276699610198536,35537188440980157873470171854352906,79660492936467883474770346387822556013440562475532,13756302622016330773350780332252828957529831944266040488461,33207904783974449820180,75117556087851800179221,1257898209957657029955302306327,38944692687600354531884589484978713,40891873363220617461502956278690330,2221528797671473080157210126990177970434587,37930991930773590356508,1053678749320159694678235250339215557217030836318745117,160187633324859440690181538999708529185,38944692687609210104026253889221156,16949922198678201822398045373802688217327710763,337644682454299560315707180920108331564,37930847780401142411821,24621389435348732077344247130502953082060124718,2535534550886862549680078303795,2535534551182082512453469057588,2535534550148938741340634198583,2535534549853646672587177701944,20771099032401516624012920167707193,2535534551182082512451590009405,2387020432536660297979678798400,20771415959560749822319662706831937,1911600680795654940527782638146,20771099040863849787360533543498308,337644114596339792437102513166068855369,184525465712713895385406775583240000645609768464990,337644682583064662491989857758230458975,28558890620151509451813686522524257,2466209906472713450907402613346,28558900526089675482175947128746599,289791906777763158809924283651164090984,101443947585965496236774806129533321845420179609845110604935786,1257825668947667377452688716396,15239491509196605432633399165085375083777599056929218149653557052551319878531381572214,27894738026043368125047,38944454999495332574027354762490488,36159455849409736716921,6277847113288921492772732012401670300308877277055291077251,40891804032533493234229237238248070,751366040181198355249445651310438463997031452672373385,24794603920237097759372,14036695174916513031689732054692493,5070913132336666471737549828750,5070913132336810586925625684623,36159744079785888428689,36159996281365021176466,8438354007677253774795458509812371,1030072509964793888285479154324,33208120996367168025237,33208120860027726181014,32617680934480944673431,37045476113661028840088,41216391910833382162625612026065561,2386981745582122912755837678234,37045007525994258084507,37044431065241954661020,37045439871558485652126,37045295756370409796255,1030072509964793888298632852128,41216273064960471637612154258567841,1267729189261932405253372228258,10142165521884763948152958690636451,10385851542738602906417452183827108,41216243335055682440810580035613349,8438354007676810980761347649974950,9817716319468299885399385527562919,413068652465683404802341196886737935416797089748729770946830381737,364228836791055485127356282627592663722,37045439871558485652139,319035490404363551419693611915342885548,1030071301776952138403402068653,7059120438022925444845341832917678,10304107880019143528116435353711279,337644682533533763769576553964515209904,337644682583064668247518231704147440305,37044431065241954661042,14036685339096487350910137165001395,114988526060193936835862850669652849332,643803781651444075310697001654,2765985239882804286623818176166197327409847,1030068883187335044397955035833,114988607486937961018789917805312062138,1030072509817219931297756230331,37045439871558485652156,10385851542737865000632304926307006,1267729188228734577747379729087,114988526297878425411871698757716914882,8438344098112162747599562595742403,2386981745434548960166161265349,334986226591490000208136304727717163718,37045295756370409796297,319034922496903111652794319682725851850,334986226591489999765468490154216370891,38944613459446695713587870778897100,2548196546845584564548161780683177544233677,2765985239314817513388170656539887715070670,1238076657496312551606000923343,1355841817540826128760945240623721103340240,1257825667914451535548186735313,114988607486937960871035812434447807186,10304583255039596262130874476770003,10884075935245223430729421172554856847270064852,41216391873348564340362195088552662,337644682454305604944805254065981862616,2228529045707235120633845756633,40891804028900812204724027772220122,114988607486937960871179936418616685276,10304662483202110526468468020720349,960720059814269966866069435102,14036685339102980784990061744206559,14036695228109691816591184771003104,9817716319468447567557114053538529,10304424798713534535634772560491235,1030071301038974269258257937124,93546631938848998686961087592148020530620287005413,1312278362279337651528174765217810003636966,1030083391035112247087541269223,334986226591486373431037816980103607016,2386981746467566612900733367017,334985658634503497718475150456691208938,12457177434907264756882493581137387314425349610856776315627,1851285632130309276821524684123872390918892,19554352550766775135300547095671533,38944454992240596794496287590953710,1238076657496294537207491441391,7716972602109025501088857538793952302015460080,19554154456181973316397352738206449,836011934210659185878593579934414260401534927480193297019931570930,51428123558050982675361160461151084885606560119301927766438643,19554154456181973442515734490624756,11794708332266468339195066903483098213768103249620865921784,9817805442688352403513587660337913,9817805439059803696941851830956794,38782482925964454350436335090381563,319035490562844057473714137451725632255,7716972602108295027333994860072778745585971968,10304662483201372620676722619691778,1034939117892495664712679640068683431967256862852746439106269252607617396468973472559786996483,10304662530355678051965987264770821,1631363214824352487858413715102197100981522960606671627,93546631900716103347507190240950434397852726309644,19554154458600120463837352816128781,10036277337309508370996634897422416371295466255,2228525420406020251993724531472,29856964829951874822243757612905233,28558890586301144014940089031897876,10304424798713829827670540131349269,19554154458599824955626611087618838,289791500505637215537536064767609189146,12359349206360820404413345754521984799793333988055610831643,119635793591897074991226274265495089951,1426203646406453473859202200352,2060145019929479681378708108065,16876678292701649848690133898375970,2060145019929515718971820094243,1426203646406453473859739202340,1743213024402977350323561575205,1426200023318577680278092362534,16795825970994305611471315230274344,1393934830279627669643348809082270298682153,2060145017715870166034166362923,2050240292608072463455361708845,157122042300372572255394467191012295091108507562798,19554293098212818487381336563135280,11683628666268220090055996152754994,114989661706785193137358731559469069107,16308800550079038218395946270077748,18255911872029598272850107732341557,1426224202425265783218413089590,1643317930611963155376500246694323557773576076014400311,16795825970994305251183345040634680,138253991814171936815566651898286682937,2060145018896498050844085203770,1034939117892362270416074623401059915269878492933429249082218317569528889270757435639941149499,1426200023318937977042495976252,1366712239546580363955553929606751016563517,11683628666268220090055996152951614,1366712239546580363954373175856447019922239,11683430591025788356809543882388288,138256507130108296112859820171941393217,1990840931387127273585348457282,16876708003261706191251681359344451,303084186616800299864174959808869937988,717515518303448555317310267174328157020163361882324139455368901446,227087666263920308013961232865542129875441101573820960371773555659383023186774,993803584331349173352311998863118097360033527039112025,9817805478956126631655690713215835,8438344104156939491753259316818780,14199400225020072074659448826213213,861709037697021438619011363679,20771574415885778080750279213036387,36997502142332281569483576286917477,10385554437128141217330561565635430,10527149620692413974282139140518070785637888873,19553956258823717182899386040234858,1733325221746545752141097087851,30845568350570460853100,3288119874385482498208415921005,128283564980385018664783566356420506481,19553956331362808765213609090986867,1034939117892495664712679640068683431967256862852746439106269252577906835526124345962208015220,170160738040769533662959641604422939512,751366040181198355249445651310438463997038049742140281,244591987909763624186192000229035127675,760289799247599611144354073624083158630596441909703615750389379967,610531448299926967311512450,90989227102747979093165479984100282184559783326598,128983095350493317943826121997978807315475684504457,20203666946983236215017780137276298,124841914806464393356065678566261688250496794444955346209799533574321987673906314184078219,17201464280091974133500795528688526,17363842320580353201711796018230160,2535592586705838500459817055121,2387036154918914060811007275922,2535592586410618535487403045779,20771574467875786934619851339707284,2535592586704703454788411044757,2535592582129947014878112363414,2466267944505857205065466098583,165508439768320238995011160230349779864,20203666998973540595094892531266457,2535592586705838485066654266266,19554580369215722666703167251133339,2535592585819259739250352567196,2466267939044846263118873605021,2535592585377042346230762025886,1312285672059610266876510682030313216521119,20203666998969998495977972689384352,20771574463039050170118827137414049,20771574470294228869703456376075170,20771574463035508359166318118286243,2466267939044485913588917711780,19554540717655698586675468476986277,2387028899739619906485035316134,19554540746671098885137655751357351,20203666994134294659068690996769704,20771653702082487701280215880283049,2466267944062630871569598624682,170161387127462157100508743357990286251,20771574454573913101669821623940012,20203666985671666329799298587931565,20771574467872245267848495725392814,20771574467872097117430748182852527,2613538739502035667554072724431374457090993,29856905399157844030683277823620018,418007777706226047664017075651938639579518276237516348544478983093,29856974738309073029412784490984374,5352799597129981891346124964091477166863791032,2535592586410618467291375449017,3451271433912802474994417948705582982161461642073737668320782744826814,3356911620577775235713084198727842752026606346398911592494329552810945,3557362783797253818510529039101854901368736205840635613013169696635688571357475786,319032975296434971006585016797335499724,11683450402905071752510227998159825,1225154774826340323530076837660871300232147,124842339809796681127162116992076395108249806570814768416493962540876317318228319440221144,364228835949253840413778244883976926169,2373951369270534390879245175894595722654682,733408569652516531889140971059191387795362537435411420,319035490562834384590336725035862569949,835966738881975034780854945757838125728197327197384240863963100135,20771574467876229782585015058150376,93546854973506954994915663637617016742925465826288,2749625097653597440090985195940519065793528,1366712241574851034881663821143466886935546,18256159463663199952351171420107773,7562635322455314186676186416846358139401818394501985303709790862062591]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 22966947023816348801164584589176129625282522060943104008260921382495927711313767210395783783703102679105520646253481790054332864671177545454580870238999423822573224470588706558637948492633258173414528814609345086173572088482193486514586249364595935353043979620541452114037670594717726269745396454841731565892420440889403729375399137868332952821773585607595419350763688808503046476371040671929315702530331907524495938127430532586777890007869269906123007919739199840709455410046640481374910025967167521856119018436933778934609632832594136215053387588476232945451199087615612348461771280344471673837638425954930850405315564495294745402852170082497161683855035927528362691626533883803899033282770401343614446813419200681188831486848570363118507835244620773468901765589441158478787042237477882258727313821289798227778966043225011753383970977769919122319284727496963422205302572670794318205648187197577907825781818061165624107081110661840919599079164278064817894205645349511522743859612985125632842540593972575167309483425644916306148071553339611153709839468609544147215217247269903362701373959254209717194100343520338220512180743192394608888737561763957013108466975317080513263080560103283159805048340737229642021451385128854024626553812497281868950997918648844943114693495086222618849237664559020351880833801894646263274232408501613677950507029233111273909291145615027128509030655447730359402193416147746596438321915506128305953767042496208285233241768610894968235219014193319203971355405575882576528384165834532524647269927033801239491473502357954050443110743870956872450834824955632623266301516516807197746512721164715386644062268619432751351362685243738387781484170698268619860740728657771168076090523817707742128566608644157176233474200187644179818800721940660173334225694199680984810460402317338029938061322249344099176343604171549515159408584145905120245273684546716564730515737860929129102411821617677308606097935747562910260221661354251811120476725288137094826865456504817965315603975671546901424329696214740520328918003342671345462895904168413198452055493568006290719122317290029304789418651811667767831757586968448832559949557551066570537469064322741469664895561043864640169923160210132704774984268870696472482054940323860276643513003601621085939861283234285141988769424374078349835930769415111663671907035562229560973195503900469641566195573181327691985249636018402018840239858176847286966755263993594066585454732230087628903241418590863499119236905313418958485090783228517338074132599507003575879665406180900593656156295881055408037746581138088731664827675542022095536614674043267752065365133510241147418561294324929068978333341751787882176610115710693193593121235200961217723767717683126722336455946330551021271133092217523057026920727849545629395938748552725369635106265826167794354083809432665304490220791496528673206781809877596484806588450265122736370320019952538593416805560880975716706735978325295366958232903336260361224478219131091442660616439324403581729335259874088978664441500791863445627772542796837241195865391450335252442867541758151657113415437465304220935594299041550546635601549480221618417513068449910374182397577486312137024659537191752745228236687486949523644337431474838962599997902129579592448892371299524688856993261476335037919203794358502976455341223936938933849994434787125267259204608353624672833298097509276792172557732986036601613699269425360119193605218595478909279726140396559805013218515618941006981003948737979207264084291223267753871769065454377754875767118003815591782115265843113550508955882185319657229754789099322969315816083982804688757563714562021200304000711070992853812432631540269405768107557657211133863634585753144603084283135328131337526290095994679941308132399682113729926735873391579530928421309488197621737151067285233851919791859765290601227525325575131863231531303324307562297503620439182094916723343085796363516379889591906229446113753081552741021886641024736564859452743436284955139635844382484903476300193809015736910976754814338393989351946969215650822203741786066699819817548128450317088667581464057058776718178143852408870970373114316515374562820936881337682380468718168658386994320514123396521779556710903695608424220050)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [112692047990190126392552233794576603898303398803578997537518593,204632709760559575266820580668938252288659029931011,204985596545651556892991489887617775736952730694664,16877015030530797865328305920029705,134467384095860878167055447415792729166507779142666,1034939117892362270416074623401059915269878492933429249082218317599270882432562552779776832523,2109658992509538397338682897420,18255911872028565255181979997451278,22581427135289880065039,30845568350569387111441,14199400225018742864237818748089363,9817716317050595892299058685162516,20771574467875786430155100827268117,170160738040767111679970377354070045719,3764950870194554634023945706688843793494854329472106568445869563320305372793254946,1771369313819150802861703882825603437837010933975948269981013843070960193363358759,3231289546075416631187289106709194210405974707252788448172046155491486480762156085,1267767879906341064549555876939,3383858400998878452143338140030958353793373124101365168050108763845839,16956173520323575589329266997627268748053498476839516279995670147435171860584377528823222343578841,3486306341977837621598560236762,26936040320434881524086893888025822,1257893374254108302674739442912,1911588587403604474133458990305,19554233674671162562282486300685555,148889844377954074544778608774235141401,33103021987555305858137285286704413,1034939119167727885580119550270169010300918638039602060045932249539844611035727119629900952862,19554293119973778622556841079059903,35569520432560378328512,8478221264222026838672339355813224532385125524726056701562003994825891029591696503413538472179138,1366734173187714668115770106970476267550148,4660951429520616889939233112218570540425120788127960928365300225915010684730467027110761457711675368768910814,26615493185034898434683681792374385964145068579545206197100362600009545209,96247409946579241802958801181496995670085834120147081723024570890933773971956029940837669659015165439]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 176521320640212277903168780136426343526283941641054172379759622771695351418485161842842860785313816139463276567346632339495769801184350730294981381338342743275913458905899660967548589985530467543666813179929455128347099175296619078114296305457771938013400875397085900860527201154432087326942963729632092292584873068082705903339425060183546837645221825188026641097655014737261009575092768668291421662850000058897187747080666179424421154128191539985553521854658988038914664033693828669740334859061601794979764259037336935795605737414250608040684392755508373297671298721956546103754581581715652310834596085802409707778310089600949115158391415730911999414917951120010800348850036481467101795639746900924355480654643890465648728357721488940892646325824640971793470281434942363794485135488470704246944950122713436927239639875682514637986580269635960032418661036662085611035774409813711949255415753860258978451819713155322921310514534473637641765015416849369300798733081229542764815393539295499581365789499954249818513116752374157217245930210315503673413139263690311757437592060491746396764771876927512295708686988577667157542227673830148159323600179196528125710433237930740531580834669401775610688428828538296770477787347168871731873008742374787814412954746320540185225421951946604219384037432138624457631876421310844569462484357062834541362224990227847111527086513522604927128139314231631912189199405661511749331650812287263997352811916375930677196096573934396174016827437329022694834171176488288427142830176068622072207513133531055988911667835567939526773740805938195979810608895577379458646015639140671602257241781648769285740454667156666137602557648427640049251215256642894419826666320322977027418523576203798621211803262306688116558220337517264346942683095572096506363299969400213879091074013313836059464902850575871683105570992686079707352343234589666679393853835356960884774910362185681223636959243802701255143633973601686711559338093865065630887550723207295809093546165317635315503367564888690304931347554065965966927700343249192992037134426220034490429517123787659758615477716591133103930736321012098029883179514643896309536079930495410066902346527531196420225407377883722929884035138054271837832209583844138571514889388257667673569062916965472468655786278163103174234735948153896020423037836725861001650208945139669926700890287862951222331282022170984567335823569312070018157309169459739213011922138879053328859086232470923082063366784399801727802197035093104337632127961007156847926290118555724372494008963279182940297921483793345274159465038112612346691302061280948972888813334342165146681011561594839410053038538716242096705955256832915603222646388331826729063741996675066568055362726228421342605140954566555724359838515001409151571363119111310860902723364179963035629863413298341002592353131571182806780199788257877022016931706428296018699503820574619595197805486213207470332090755515540775470760803111561091684054724716334860920060190784907862742172973492964289462675611586485)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11419266589442883630173454338232898965065020955,5877939782690777017902419343674005911091881977855983402015152073717282,227087334643063418635953175660714311158674817988511072434835529757978167719481,126335341695279282907729437288838990515248857182568610845450714022514930279207649306326588,126335341695279282907729437288838990515248857182568610845450714022514930279207649306326589,1312282348989610845448694322557170812466755,126335341643391756426710999588295444017496039937128370645198928792468339913755653495175040,2749647030889063719749064349331554887645064,1426200023318577680274602538897,126335341643391756426710999588295443975590403311462643640063570341271343116905416933619603,4991675297235271586599498725271,8631736314430748218792137603322575365079066596847242196895,8478221260739914162369445267537245969265519042565948189591048220165526588421968142274895064184827,126335341695279282907068915303480030155138712831961553315735963160916672516743922643482620,102253791876358557220082441693703579838186637986567252594964479]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 36024150157177911674250500057923121146047675243422694455207356853698468343442041673255012212525158470494148650917702281081293668440362017820856731357658121254977328651641410791154244488121971913167859296048630845142348109280364415003325855505671287920400477557053518615257005236038514569639578471887720659742649935181210842354971272320193686956269791281244994074961227676539386175746616626414185520541072492084974713482488772307476637279714146220983326356855973876443148765277299769454471580550136301609889562107204782285354402201880965900521140198910301209788380724541750624494975826620041091850400101346792877497611893696231985923256686810941007457887843588665164490393011160162214942876571335056810099723131741370615994661274503462227926251585457567553475039870974708805768297658243800412544099535638468064139994700598891752036590158921268071307569841278899822604558505368592920787428260678005986818299125522579020159166965222246631917591543721395519421062453073251674294040552187594449794442242570650671692199200473551624341303993994078976147269489488854609892384269437420169735506118330419749391700095409979681155374803594759642310314739749971195993513026942078649498487544624658690662726189492618324320372637411647009590146466016149516904623861973925367821837974225908705005038474188180492830945526853687673424679411272525457099741424032211893128434803166645656636572830482421316332999580428895073701021746296362453489225811686621023089839835597371622730771285482797998609488426936429474613989732646683053217150128119868535687856081336217264035041447498311637087661397666562120511321456161153246688725736178322312753066736420734510329316898717125849985870295391964265941799077320616091031177509048860221633156896083875323526636876863108393427473318641942672514530594012760871469013575197989702761340749496380234634398343143842165111790280820560524575511472975460052028103117559020907585319548670893968316071385011908335915382984911652925768038943827657595600483022397145529649314508405878548901491223727108684790342254299301999840421418148886311212787722769279909240176480740375999803083637162902118511810590737330542051977929785904540112976159365734531029992476677737233936190777473739339294830379069785293130338976253966767368226775615053020903447627367482651662044151509115226956272237575683275144437377301910845478515671863321808577798173314940536261830857005402985202347291912292128741919317180539033336208116776724029509643755897922038802233402664371027795645465291707500454237686489642001145807295387688201555247684725960601679022686659414848503651268422373138907869914407791404442935922342213058124831887469536254689505440366496244999197049448481379007046343013978486947209313989430003875494187767511087164073050079472111252075986718531338081170105581295471689146533195242809141375895933293394199473799549251717231115385952823643601641144756)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1860308493750646674995618745453109615078579980624577684656103070366208299815254039,15421794634203095266932495066930596188426562904231279741218683043429427356504137250960,10036277337309508370996634897422451557278529700,19554540746667261926233761047492774,19554471370042137145224853465020583,15421794634203095509575307085056039481232179662484534014593806092308316363124841232553,15421794634203095266932495066930596188426562904231279740891866873058086963930768455850,168825586501831345954256399911691237548,13731926382360396385415947527518610888760631973127867971758,114988526337492505783542137617920932015,140912934811337505180836250700242761962,1393953442067944868701392162080277924526446,8478221264222026838650628339081227745743205923131291093233685875060501798007826694741381833931163,2387020435487995126805879699871,413070058462903356490601858754127993791450761894637377885638867394,10304662530353907020419723071961542,124842764746382057623033994786000476059888899463691087477220145047120101424613106225625575,3723877189607836872532012284392,1897364677730371582996790143340189834779164557960507396869852583375423019298699775]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1101880923925182830346706712331059505956355068984947501776468748140846230249932460892708402386711318894796281760380900110075684028482582011181088643412217932243336428952288242225811829454377913853902070764239114004238060698369285574833101447625061343432516906827446991873641646036818300839299754977003485952908235835851005186338567878041486142111140319482322458840206637967004709222928787088143280015546229861870355729822977413986555499118232202044981419718060893906742949963462394418806952467051596804585764235184489262142859258829874867249584254432589531960762643260489880654246981469246334977084009619781275504011829082748969036949422888236583036613136151446334326261301732646231816541932902242623557070223747293140604630751331017028862321571486652471866354197960817572444617561140874314005108636829016354368075995125156642437619542236281275650784876486175563535704611659435407340101360797883428143831998851623884955663273161583600575151943365706598741373505534154403471089263269257688773348475843396953581691294004209473414682828460005763094153694394511994490525970248304042663244845729614509045914262990162947027461166204283297060830847646732970017134147168107381220367081208584774001596111664303044762180821180635464158339542912731576018163729368581827461678562659490697769749852571055335868896171652686990082590012262100133834748618522853540075045726681511066074683913821264227114010912896162908251591861088335347302566987769399437870348871424500134586543657180488968172382916320631117554104068362318237590274435542330447808255026145701650194897331891231642979002737420095912299365793650504560098954593045533293956165503868582545362641513635220650536574994357244292449871082592240384665674328374386835919873123528401324316082769575120312876806360567311056104344394351772572286405475619124937847674970904697085694610422795511946915972051269256872293042279253996208561239047268802498686590755611545703370906830790148938977617885700402604865027074980502127899566923736616938293769838085253646961507224186069180997186523686272384968840235319944654135536563384115010125615182302520064907594697359548415696156806963127559792568849637785922987428360242248209035582346737269056226146114898459932556105330813757946061102253055084794214319206058100197544356226888027420690450992760530307843429030790077912261406171128901004546584448774059368097434141874594516678991594362801038811145530201395161502724249538374239970546456234115332657095593505213837061254858522884014067329146045103537482325737199820901038626097318060225417966240122649874766716287336836300265264823319073197242183173361915020746070075233114518069844022378443431577206944760623517609722680169274575393684768419340592255061487575512077495730014209553378513969357337109033988328581587323344122323988794280666743770547541909557542608636025648037136205655164238500568320767823430826888580516)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [142244596696247047761747397426782255695,126335341695279282907068915303480030155138712831961553315735765090510386855899938783607376,15543211439967204007937682449528290909264365405365123902082788673434179068455522155097,75760681651240632044696786827471972175951560536928566402836279212174151424734222821210965533207361019433957571270,126335341643391756426710999588295444017496039937128370645198730722062054252911669635300161,126335341643391756426710999588295443975590403311462643638441056801141723747327230374689688,620619780107341602273718222137132188711810731144936078493532174416838002001057559246735312934438522307958179157359615]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 747628201071926818022204964393580919147866634967171557775248026271456860540158983884262132171067298808060904992376079189949291863549030317672776877107124173064078872662188671822739993253158172788625073472250755356420930465283373178352437729371722032429438516427087310458571548005247859435244623503424832882030670720411207604664848436150606676319089076250214711969479931510835172952513624107919728576890782067664134262102184980085574391044094400275542161389551534157349614159972221279029236761401886946806251864471076679941988040095434712164382220634141705892107188763969508537200874107569568322016748980455404887970301590514325436752534375517170233553483054677360168012726450790371125296590883310333685071219709125489297129253553152899362548828926867028965294386626940230378044255774566754871295216766047391860020566898349207714862560311893800881594847224508401746794067084824644320010576998537692983897008104556571145279213912734195403803203122744344687256322249902120867984811021631369196786588632831362988283200176901857807362211958147137568085041813898734305825447588726169569745152605407958907084549191294413544821508995845630727643091647559003759281228653761327570378076266579989291008736016326843865744544674625073275817484402290280021796240017831846601354156119001899687903071870644258854659300900731793687848061069253893228310133367113008905190796800587095148343862034406814476634038658332871560984923079444963117698215761090105608058430697765783539095313131431675923259892177396722418582205468670565449562440758068766974617645089040336007306168597376199388740886643040547873296267280327341180330226250651347250563760530149323667815352278740388032172923907279992554998246482572445142120636406330374950497840018500724691799472015787483935901991773811735679278889649175847599008503030253332686649623036574776801030875175500165154092904444850089914897015968688451408142847796656201267652007115708658297207088018354380608659007937580138206735424621518778822254976788528526744178740203830829810066264862708284980132625116457909553141704828802773130300134875208678534401969998868762063617341485369616191132132823236313094434695464779729362100979347185947206614846628829594852600195479604819368172979731592280793253054762562423967434667905968074387673479734179752909514617292149338457425648022861014728721652281273646729766120688102089772869625021273175727380436600586775947689635297470688373967672818867451917997535994741836498669785603151832841143923704723695191855941185092866981957731793408243125294227932345519348548267244156365613934154123589647677039359300184694692378439905834331603236857962579699690156279844365225302321291691690174370468838135468922057808358638979592543501246959894566110971650651039078956181155046393583405550927561625062183239547231722831767849140)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1882543290307995027701720589224926292532539417020419890231081222605453435108179075,10385237518433750209812224358857860,74527260277493094530181,1198462582880386551709876927622,2386981746467566628293896158344,20203666946983236160974584608832649,3644646609242095490236916481162,4991675296940123685818729282702,2069082299643335165261950204491633072389264,14603978709947192748305826134998166,15421794641440101504786742639864142861613907757565360879092960074170587550773623766199,10750184340468047047859177008174673371253456059,20122051956274826554981376516078781,36750256177261958511806,8118413265522240329216083730537981940565916864,1350389320245119387620970065155448862522562,36749823655775870500035,33208048793623636589764,33207904660843374689477,36997412994932236505118544918854854,36997412994932236469089747899890887,23466870864023688690888,35569087902278197296331,35569628400205790035148,35569520436958424841421,35274192194281541319887,319032975336057515630780924444168273104,19553976183142990896944930668166353,14280529863435858267098835233291474,30845568346171340602579,36997412994930759648567999171509460,303082807244514861064939386308162862295,19554580369210999795603806972656857,2466267937863894141124943133914,1679326774710697267865146436521751110732973415869299932,15421794621538114650717938894436321790913730117965396732719187151160437311263918374109,36997412993715193163220819190070496,6972804756407366298735789646738558900676243578006758954233991184710341344380206853370423130079075880287714529,40891804028897860221205290345413858,1643313179616490225834548598804751378102710446443740388,14199400200840226471945235253968102,2535592585376537881480249588967,1312285671410553345263997951052347645476072,334985658654321413956186462763218484457,334986226591486373430731440250088439018,20771574470294228725544260723129579,334985658634503497718150761527189814508,2466267934911910791726265646317,19554540707981340046257289838574830,38944613459446694974918353094294767,16876698115459937455373359801449713,2387020429880184928405155331316,20771574467872244691383319874092277,303084186616800292780480968582647889143,121313512667740962979155119528543076276809014820088,303083537549986050617209313988629347577,134465956837265841913997780406142033701107562822906,227087334643010756865664042788810727382045105297027018514588555280057985776892,2749625096193244116198960733310068602813694,148888221507852150630163824284348824831,3451271433912802474994417368771865634163519201777733129089819209121024,1366712239546451609727806831041043403226369,19553956360385292577325120567655683,19554154448928418254548197777718532,319032975296434963922927142317788347653,3383858400998878452140779084896157166934471088700235413113308040510726,1312285672627339450649925839864251699281159,10750216996937552882728275690520895487048531209,1350352097479781365186255307161308840443164,8478221253775263828800055339355244613384948091093850218706839736226671513709055521032825217859065,751370059176711417806908398605345598771656517292244479]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 433985959708589606105641624273095968590924948674159961985896381557540435068747513217291285969830430998197608624666945832370401904808695589621826312091495505519770739620056528039441852136050959523392745372454526352179613638113188053721238075609758253282645943930613534313779476948459885607986332902577270732096583980229572000203436209005094693655492894169605094982605155752115028947665127992748405559028088295418307033263575242396967140112472689053860462464329457715978484555077049883679911148088142080694209702642732947074958783395926340881931368097406926518858717860427806962709995371334606984439538167343835359183354948668066017817343986459488617369893731899867378627073168384964822322247772498327054121618686025673288925170060840807536341246825174912545534472119841753994078639092801338273405495371405043672071075140423497918703923374037811737168664849530625552407425668583969956935007127815654130267397028286222830515445185264353218630419057602025897779469855575734151559733080776963966010602050926713566762776096381644737033753614091967925491479918694383179801236469030905536278700808941848505962961237242871575562468062163308617424603460374360572582628253500751905647037199327959982440635090616707512645798163951234899853576340312108629117186391528394443746601668350031378547899190222155926503946885931934392630140504470296705830477471251632935361539276581342022540066974235507501984358543851806692559738311127355582959588862088994235608979632161826454714561810087014246128333961339494296179603064178492050701769088657861911215301396639163446969198834499749973211775301651935353313633738763165164467834695286972809512760597730014114816998959016638211369148924075218959963597241385307689467801630454143393195793153714138235188736779041298646880513247866360212889286248978579435987900156128760280552204594763442544564094122474924732731654912235526070281783997399631493751390981793590567898367345801366527840786639396325662758378528254675509803606511846146755476001231815881946866377365098743518465622819451081461006552424558460474773524738347179151099881834080021800613535323260590312418078162346708419608347769049818854162353914424023652818281479823411845777043158415526152844111232693479749200827036340816863695441017630987847521633173300910885254703654293099042387619277459864464564157515112761894162922726496102847275354341342031571903966619306748286520797418254395468101335423227004568569046594622960622880363533487045014522959214272815432986453991026355106865784178518425795961832466918130119383315538616986530340555422134197099336228308899675114269204019566449386011856704212702353291630708809957722537530371556146777632199920749788476444261608609376082508053221697975251115685311847135120837331699889929790717024068948758325039134416319918186567087756065402034331255045432803403280173671152300243756725920333215026868471979437701955849768063943227487428263537162744634011405788703602065345534012285462431015388959977672559992185067433897721333983176793679493163218875502666299732018193363173572748326562155277551555953926530963909063705284894492699789382388335418770806005301954055344849201197242080946964245120692277005663592500343036282201274337788854724929)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [10385851542737865000625706782801535,23762162888793997196980,1350361405726922347851711104100805563236037,126335341539601336313703194513822242275294557657993799155800771106091453567236307012402938,126335341539601336313703194513822242275294557657993799155800959272977424945038091679284988,126335341539601336313703194513822242275294557658004696832416857638883043155002076719857560,69453588596499879211936840316288655827057549898486526250707469896311969424400244488221931422068359079,568963797782527020451683381741676416664368337764124014912905798641963645932195024376027158471583297814452,8478221253775263828800055339355244613384948091093850218695943387540318344414385435755351176757200,10705403157717732903428275107776937028278140882,8478221253775263828800055339355244613384948091093850218695943388108394184042455186000294856212461,26505564041994513929407985845807080540452299658465371091112222982987694079]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 81928234253074949872585165549293176310167711734275320160618750827191886018353945725197946787991266478033534304528601040363767455616994030242820083219604430588712990663416872226088279583310047870903991761455284140054551088749047603441206112062701503569593838868357664246456074294046004065054286952432775985557402060767837684750360124830592607396210920503833863357750830666141291222122867147840890282921133923336611984483977319508251429447040358071828225807465676263559247151461452357528812903456411807804690056621337117364990976934767410988381697372849755410413575820767176163322042418851074551282178041658968996781414336654083361170576541417676314391280914679933355687911075565651159726508909412733685922646446721534821143617761732827684887464572354467520484301931148808566460634926008888245141992168755126226741369636695166297616936609455324123308802162779578474978062139229947880857789747622233860233604176533997893070840875392304850965136351352683892516828110848632658694106145625939290277368383282436567552485711671111067479513557628830204897395403053090162047506332755063881941651645621459480520106130718291991305091608159431278869689442963103074455139254749879463581510996677904604561492169865811432693728435336228638172798305148518257389051067139311126482739633616310514616954347374640154128203975431244340351092065251845600747636823899384046709859802787064983477589461585557613121886323621510220521827655905615881929282755445572179694736635064356374755934509243394209869652241692508856820122810252995370376219689832152882286002246432285981020895889376745558636344465055970662558918069273149755109057217396276563671575973423461216357908805039712864029565171662400775789151457272830093318522256876169306295189291294575037486433582919739403019074355702831975161016373317351227588316423502511821890100952504030385353588745722839249283772627612116303193658615231991003965832487472589300201801810574219241978095518349223962656292849655664481270310283350346562130931051148558131758307864859099339963846901381321016406520473617420786098610961220283570521395237599670032772358352083489974818715093753494016615224851305211821474039994696299031536857643769699767855927951035593884804740324261909320399514570951373419970856032466398392166231002308425395697613041420485587247933454100080033198520030148254750912307363137315087841337004955792837984730691407856933989670495252749406094435347071703602598014874711145456174682271799226282276785853466710258241485028483759494754426529903397310459943456308747374806256274385453887149945942740089174218866491377053732067004684260003659833794003447693968711872565266135322381383218798911819784354270584411826626140178960543899665019690328211897476655351153800692293542039376130291022798937582929512486129906036398321895688809790846409130940751450399504374238552370285416206272505547904433812030007055741751033437598773192774705719357234863518914266758289355463401117984372201967484495990005)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [334986226591506925169610909536163053877,1901693513631441251749557551475,3383868273422320894921367239051590462776110430963977654826505628402089,1882543288761397247220623411444160971543027773981214644719034248827067065270649343]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1950391836248438368132051361079975480953974303853258420091055715911306862662378664140568859386722002108882444130428119608639736345169132087853265611018075563069651041775656755188295447671342620772225916201226357356134701971408248137114276864608915984711174578917893840219582230514770010144964200877167932141065286093058157113419247891497219301697013455836487696797509143567149659234423866951731602903649032751710136780764665672898231998875562604530370665883614518742100483172808155292319086064425058081929169462573961463646981206435688316066282039556523376500356498034727858973783655319853989975909891952652792336088422652777476139268443471520894520049772436138855228440828608898609567190835336517092117390750697538439866585365027138888722061593124504386380489637015731232787525890688710870768134135813999796762129606411438624845320753367974744380132275543558005403982853533192879649233343096329428770379170319468606735925564441750220405852182868180900950884545687396620076290652957254256357598332192470933375457537328537012194550732479362434620222090902417554810566468678449903758557358100626570655027168494222752393187535910153714821094037044061492416682635644195673414523089736076054739091799538110991152033784564948946467997872745583744272914087933202574951812116525508331513836660096034206669247538076105635202653409518495258791442385201176431177441220466005920395493543757030047067223333794554767181652110117449981499474685690015807758144986024503294801548873328942668183684288401448420057193035166965422094872845334581375660291759554306011699442248764580946872374799291391331844986365958127031888959318628694198511499547327454851064485957154674064319045828737611863287108578965214816223044279408955886904750684152465477334326753983230276874579378015120309863135323059414537373145504868309387073426041035837163106067850377659442511262466245629812216406657529096719609001949262146106467873416688898572254837744149184540444918519343581957527943253625837969584155928785953750121682275946136439516502881092137080681447476983989924623823008329228369127546784382730403805453866800553396194101723683697588845879500753481218574012905462835787241058538464514834315256400402418621731417480646424720112708187472646425400759379317578887850642155225730180360263989032952991935482946104267452683971814456089837693918283178486653132267061236168968905800405914370270961494695504161301437686463339979436013275591360188488318710388400541501378411999329678926229442126890057248832845406636076296541293711184211609017292680652918579908352837042616584875407226647927217019855232038938052186091223741038040575434089349683197644982447064491579690018054875638111957567005706555191950071333890728776387144768158647457404699496349960966405312708960553489820398675453556326725450496490053073448514846666190251376555509783291193138447950454651870351023250646116284593945864851744626464416453390645133120)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [28052081000228269161511579372282904900748254786366906297187227786807460592]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 241 s25 16896 (Replay.Compact.unpack 241 16896 1840303482590066549355003550880282946042052311196118511852178826678414196466890896961109369314156820420424142051886575314547392263704199350172346213828331260721349760525087349108042429928896193380174043698371640147530392962328033829524576861603876393194845060283245887403056972181583365471224516526765741266886208358402887352359041754285588983678344181664438613751741186976321300802354677695577339363171533250944981201332675525971631993889908493426141321298353557067896031693948069773814724875293055801273392290753886358014272222640158696076861952285729730589284714562978582363647985841698296287700643412086317027278267649625718952265764238160866318630465136045817818831535940254791102538251001091783186550912931693088793282963869810999566070199597140502804459187623728883090843324080798864207823112524526587878779465759254125413914192791603959026348111073953665995571865669001005820985565195538658244997644776804666534009773557762970175532818090549025812626533899669059840502940249585928896323077070947850899344260876608122754118717250628113748000408005035669498107460675781055504245319222372738759418834222132051258864058659374531710393812926429845059001083025666405546068947089683761086538930946269109273124279123761787034944705970329749175688332106209171071238075734294490303043201455753070913701992595600505181686930191785204654471283767213929661108)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Claims f s0) : Sat f 32566525313674753300084518128338168920995178896127256889763879854003408338952 := by
  have h := step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (init c)))))))))))))))))))))))))) 17136
  rw [show get s26 17136 = 32566525313674753300084518128338168920995178896127256889763879854003408338952 by decide +kernel] at h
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
theorem block27 (f : Nat → Bool) (h : Replay.Sat f 32566525313674753300084518128338168920995178896127256889763879854003408338952)
    (b1 : f 1 = true)
    (b9 : f 9 = true)
    (b13 : f 13 = true)
    (b22 : f 22 = true)
    (b23 : f 23 = false)
    (b49 : f 49 = true)
    (b55 : f 55 = false)
    (b61 : f 61 = true)
    (b63 : f 63 = true)
    (b65 : f 65 = true)
    (b76 : f 76 = true)
    (b77 : f 77 = true)
    (b84 : f 84 = false)
    (b86 : f 86 = true)
    (b87 : f 87 = true)
    (b113 : f 113 = true)
    (b125 : f 125 = true)
    (b127 : f 127 = false) : False := by
  obtain ⟨i,hit,ok⟩ := h
  have lo : i < 255 := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 32566525313674753300084518128338168920995178896127256889763879854003408338952 < 2^255 by decide +kernel) (Nat.pow_le_pow_right (by decide) h))] at hit
    contradiction
  have c := (show ∀ z : Fin 255, (32566525313674753300084518128338168920995178896127256889763879854003408338952 : Nat).testBit z.val → z.val=3 ∨ z.val=19 ∨ z.val=27 ∨ z.val=45 ∨ z.val=46 ∨ z.val=99 ∨ z.val=110 ∨ z.val=123 ∨ z.val=127 ∨ z.val=131 ∨ z.val=153 ∨ z.val=155 ∨ z.val=168 ∨ z.val=173 ∨ z.val=175 ∨ z.val=227 ∨ z.val=251 ∨ z.val=254 by decide +kernel) ⟨i,lo⟩ hit
  rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [b1,b9,b13,b22,b23,b49,b55,b61,b63,b65,b76,b77,b84,b86,b87,b113,b125,b127] at ok
set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have b55 : total t p u 55 = false := by
    have eq : total t p u 55 = true ↔ (∃ i, q i = (fun h : Fin 6 => (54 : Nat).testBit h.val) ∧ s i = s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 54 0) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 54 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j5.mp (eq.mp z))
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
  have b84 : total t p u 84 = false := by
    have eq : total t p u 84 = true ↔ (∃ i, q i = (fun h : Fin 6 => (19 : Nat).testBit h.val) ∧ s i ≠ s 0) := by
      rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
      change assign p (slot 19 1) = true ↔ _
      rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
      simp [Q7.FiveReach.Seen,col,Q7.FiveReach.layer,p,fun w => coord27 w 19 (by decide)]
    exact Bool.eq_false_iff.mpr (fun z => j7.mp (eq.mp z))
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
