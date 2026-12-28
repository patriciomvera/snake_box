import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H1_R1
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
namespace CertK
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
end CertK

namespace CertK
open Wedge
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,40,48]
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

end CertK

open Wedge
namespace Q7.KReach
open  CertK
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
          unfold CertK.near at edge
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

end Q7.KReach

end
section
namespace Q7.KReach
open  CertK Wedge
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
  rw [←h.ord.2,CertK.near,proj,proj,side,side]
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
  unfold CertK.near at e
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

end Q7.KReach

end
section
namespace Q7.KReach
open  CertK Wedge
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


end Q7.KReach

end
section
namespace Q7.KReach
open Wedge CertK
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

end Q7.KReach

end
section
namespace Q7.KReach
open Wedge CertK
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

end Q7.KReach

end
section
namespace Q7.KReach
open CertK Wedge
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
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Wedge.Glued.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))

end Q7.KReach

end
section
namespace Q7.KReach
open CertK Wedge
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



end Q7.KReach

end
section
namespace Wedge.Glued
open Wedge
open Q7.KReach (middle basePhysical)
variable {p : Path}
theorem phaseK (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (Q7.KReach.total t0 p d)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [1578+x,1578+z]) := by
  let f := Q7.KReach.total t0 p d
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f Q7.KReach.total extend
    rw [if_pos (by unfold inside at bv;omega)]
    exact basePhysical _ bv
  have ext (v : Nat) (bv : inside v) : f (1578+v) = phase p v := by
    unfold inside at bv
    unfold f Q7.KReach.total extend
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
namespace Wedge.KFifth
open Wedge CertK Q7.KReach
def Fits (r xs d : List Nat) := ∃ x ∈ xs, x ∈ d ∧ d ⊆ r ++ [x]
variable {r xs d t : List Nat} {p : Path}
theorem pick (fit : Fits r xs d) (ok : ∀ x ∈ xs, x<64) :
    CertK.Valid (Q7.KReach.total t p d) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,a,b,_⟩ := fit
  exact anyOk (g:=fun x => pos (D x)) a (posOk ((delta _ (ok _ a)).mpr b))
theorem gone (h : Physical d t p) (fit : Fits r xs d) (y : Nat)
    (ok : y<64 ∧ y ∉ r ∧ y ∉ xs) :
    CertK.Valid (Q7.KReach.total t p d) (neg (slot y 0) ||| neg (slot y 1)) := by
  apply absent h _ ok.1
  obtain ⟨x,a,_,b⟩ := fit
  intro m
  have z := (List.mem_append.mp (b m)).resolve_left ok.2.1
  exact ok.2.2 ((List.mem_singleton.mp z).symm ▸ a)

end Wedge.KFifth

end


namespace Wedge
theorem separate (s : Fin 52 → Bool) (q : Fin 52 → (Fin 6 → Bool))
    (rel : ∀ i j, ((s i=s j ∧ (∃ a, (q i) a ≠ (q j) a ∧ ∀ b, b ≠ a → (q i) b = (q j) b)) ∨ (s i ≠ s j ∧ q i=q j)) ↔
      i.val+1=j.val ∨ j.val+1=i.val)
    (x y : (Fin 6 → Bool))
    (px : ∃ i j, s i ≠ s j ∧ q i=x ∧ q j=x)
    (py : ∃ i j, s i ≠ s j ∧ q i=y ∧ q j=y) : ¬ (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j) := by
  intro e
  have both (z : (Fin 6 → Bool)) (h : ∃ i j, s i ≠ s j ∧ q i=z ∧ q j=z) (b : Bool) :
      ∃ i, s i=b ∧ q i=z := by
    obtain ⟨i,j,ne,a,c⟩ := h
    by_cases eq : s i=b
    · exact ⟨i,eq,a⟩
    exact ⟨j,by cases g : s i <;> cases f : s j <;> cases b <;> simp_all,c⟩
  obtain ⟨i,si,ix⟩ := both x px false
  obtain ⟨j,sj,jx⟩ := both x px true
  obtain ⟨l,sl,ly⟩ := both y py false
  obtain ⟨m,sm,my⟩ := both y py true
  have ij := (rel i j).mp (.inr ⟨by simp [si,sj],ix.trans jx.symm⟩)
  have lm := (rel l m).mp (.inr ⟨by simp [sl,sm],ly.trans my.symm⟩)
  have il := (rel i l).mp (.inl ⟨si.trans sl.symm,by rwa [ix,ly]⟩)
  have jm := (rel j m).mp (.inl ⟨sj.trans sm.symm,by rwa [jx,my]⟩)
  have im : i ≠ m := by rintro rfl; simp [si] at sm
  have jl : j ≠ l := by rintro rfl; simp [sj] at sl
  omega


end Wedge

namespace Q7.KReach
open CertK Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)
include h
open Wedge.Slack hiding mult side
omit h in
theorem tripleLoss (s w : List Nat) (x y z : Nat) (l : List Nat)
    (a : x ∈ l) (b : y ∈ l) (c : z ∈ l) (ab : x ≠ y) (ac : x ≠ z) (bc : y ≠ z) :
    penalty s w x + penalty s w y + penalty s w z ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at a
  | cons j l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp a with rfl|ax
    ·
      have := pair s w l y z ((List.mem_cons.mp b).resolve_left (Ne.symm ab))
        ((List.mem_cons.mp c).resolve_left (Ne.symm ac)) bc
      omega
    rcases List.mem_cons.mp b with rfl|byy
    · have := pair s w l x z ax ((List.mem_cons.mp c).resolve_left (Ne.symm bc)) ac
      omega
    rcases List.mem_cons.mp c with rfl|cz
    · have := pair s w l x y ax byy ab
      omega
    have := ih ax byy cz
    omega

def cost (x : Nat) := if CertK.mult x = 0 then 1 else CertK.mult x - 1
theorem pay (x a : Nat) (b : eligible x a)
    (fail : ¬ Valid (total t p d) (regularClause x a)) :
    cost x ≤ penalty ports t x := by
  have no : penalty ports t x ≠ 0 := fun m => fail (reg h x a b m)
  unfold penalty at no ⊢
  unfold cost CertK.mult
  by_cases u : t.contains x = true
  · rw [if_pos u] at no ⊢
    split <;> omega
  · rw [if_neg u] at no ⊢
    split at no <;> split <;> omega
theorem lim : ((Wedge.Slack.side true).map (penalty ports t)).sum ≤ 2 := by
  have z := charge5_0 h.sh h.sub
  unfold losses at z
  rw [sumLoss] at z
  unfold ports
  omega
theorem two (x a y b : Nat)
    (ok : eligible x a ∧ eligible y b ∧ x≠y ∧ 2 < cost x + cost y) :
    Valid (total t p d) (regularClause x a ||| regularClause y b) := by
  rcases ok with ⟨X,Y,N,H⟩
  apply Classical.byContradiction;intro n
  have i := pay h x a X (fun v => n (left v))
  have j := pay h y b Y (fun v => n (right v))
  have := pair ports t (Wedge.Slack.side true) x y X.1 Y.1 N
  have := lim h
  omega
theorem three (x a y b z c : Nat)
    (ok : eligible x a ∧ eligible y b ∧ eligible z c ∧ x≠y ∧ x≠z ∧ y≠z ∧ 2 < cost x + cost y + cost z) :
    Valid (total t p d) (regularClause x a ||| (regularClause y b ||| regularClause z c)) := by
  rcases ok with ⟨X,Y,Z,N,M,L,H⟩
  apply Classical.byContradiction;intro n
  have i := pay h x a X (fun v => n (left v))
  have j := pay h y b Y (fun v => n (right (left v)))
  have k := pay h z c Z (fun v => n (right (right v)))
  have := tripleLoss ports t x y z (Wedge.Slack.side true) X.1 Y.1 Z.1 N M L
  have := lim h
  omega

end Q7.KReach

namespace Q7.KReach
open Wedge CertK
set_option maxHeartbeats 5000000 in
def back (i : Fin 52) : Fin 52 := ⟨51-i.val,by omega⟩
set_option maxHeartbeats 5000000 in
theorem bb (i : Fin 52) : back (back i) = i := by unfold back;apply Fin.ext;simp;omega
set_option maxHeartbeats 5000000 in
def rev5 (p : Path) : Path := fun i => p (back i)
set_option maxHeartbeats 5000000 in
theorem revGood {p} (h : Good p) : Good (rev5 p) := by
  constructor
  · intro i j eq
    have a : back i = back j := h.1 eq
    simpa [bb] using congrArg back a
  intro i j
  unfold rev5
  rw [h.2]
  unfold back
  simp only
  omega
set_option maxHeartbeats 5000000 in
theorem revD {p x} (h : Double p x) : Double (rev5 p) x := by
  obtain ⟨i,j,u,a,b,c⟩ := h
  exact ⟨back j,back i,by unfold back;simp only;omega,
    by unfold col rev5;rw [bb];exact b,by unfold col rev5;rw [bb];exact a,
    by unfold rev5;rw [bb,bb];exact Ne.symm c⟩
variable {p : Path} {d t : List Nat} (h : Physical d t p)
include h in
set_option maxHeartbeats 5000000 in
theorem revPhys : Physical d t (rev5 p) := by
  have e : rev5 (rev5 p) = p := by funext i;simp [rev5,bb]
  have a (x) : x ∈ d ↔ Double (rev5 p) x := by
    rw [h.sh.ports]
    exact ⟨revD,fun m => e ▸ revD m⟩
  have g := revGood h.ord
  have b : Sheet (rev5 p) 5 t d := by
    refine ⟨g,h.sh.nd,h.sh.distinct,?_,a,h.sh.size,h.sh.area,?_⟩
    · intro x
      rw [h.sh.seen]
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨back j,by unfold col rev5;rw [bb]⟩
      rintro ⟨j,rfl⟩
      exact ⟨back j,rfl⟩
    · change _ = t.length + bit (col p 51) + bit (col p 0)
      have := h.sh.balance
      omega
  have sides : (rev5 p 0).1 ≠ (rev5 p 51).1 := by
    change (p 51).1 ≠ (p 0).1
    exact Ne.symm h.num
  exact ⟨g,b,sides,fun x hx => revD (h.dbl x hx)⟩
set_option maxHeartbeats 5000000 in
def N0 : List Nat := [1,2,4,8,16,32]
set_option maxHeartbeats 5000000 in
def oriented (p : Path) :=
  ∀ x ∈ N0, Seen p x 1 → ∃ y ∈ N0, y < x ∧ Seen p y 0
include h in
set_option maxHeartbeats 5000000 in
theorem swapLayer (i : Fin 52) : layer (rev5 p) (back i) + layer p i = 1 := by
  unfold layer rev5
  rw [bb,show back 0=51 by rfl]
  have a := h.num
  cases l : (p 0).1 <;> cases r : (p 51).1 <;> cases (p i).1 <;> simp_all
include h in
set_option maxHeartbeats 5000000 in
theorem opposite {x a b} (u : Seen p x a) (v : Seen p x b) (ne : a ≠ b) (nx : x ∈ N0) : False := by
  obtain ⟨i,r,l⟩ := u
  obtain ⟨j,s,k⟩ := v
  have m : (p i).1 ≠ (p j).1 := fun e => ne (l.symm.trans (((layer_eq p i j).mpr e).trans k))
  have z : Double p x := by
    rcases Wedge.close h.ord (r.trans s.symm) with w|w|w
    · subst j;exact False.elim (m rfl)
    · exact ⟨i,j,w,r,s,m⟩
    exact ⟨j,i,w,s,r,Ne.symm m⟩
  obtain ⟨u,pu,hu⟩ := h.sh.port 0 (h.sub (by decide))
  obtain ⟨v,pv,hv⟩ := h.sh.port x ((h.sh.ports x).mpr z)
  have test : ∀ x ∈ N0, adjacent 0 x = true := by decide
  exact Wedge.separate (fun i => (p i).1) (fun i => (p i).2) h.ord.2 u v pu pv
    ((adj_pack _ _).mp (by rw [hu,hv]; exact test _ nx))
include h in
set_option maxHeartbeats 5000000 in
theorem orient : ∃ q, Physical d t q ∧ oriented q := by
  by_cases o : oriented p
  · exact ⟨p,h,o⟩
  unfold oriented at o
  obtain ⟨x,t0⟩ := Classical.not_forall.mp o
  obtain ⟨u,m⟩ := Classical.not_imp.mp t0
  obtain ⟨a,no⟩ := Classical.not_imp.mp m
  refine ⟨rev5 p,revPhys h,?_⟩
  intro y v w
  have z : Seen p y 0 := by
    obtain ⟨i,r,l⟩ := w
    have := swapLayer h (back i)
    rw [bb] at this
    exact ⟨back i,r,by omega⟩
  have lt : x < y := by
    rcases Nat.lt_trichotomy x y with b|b|b
    · exact b
    · subst y;exact False.elim (opposite h a z (by decide) u)
    exact False.elim (no ⟨y,v,b,z⟩)
  obtain ⟨i,r,l⟩ := a
  have := swapLayer h i
  exact ⟨x,u,lt,back i,by unfold col rev5;rw [bb];exact r,by omega⟩
set_option maxHeartbeats 5000000 in
theorem orientC (o : oriented p) (x : Nat) (xs : List Nat)
    (ok : x ∈ N0 ∧ x < 64 ∧ ∀ y ∈ N0, y < x → y ∈ xs) :
    Valid (total t p d) (neg (slot x 1) ||| lits (fun z => pos (slot z 0)) xs) := by
  by_cases a : total t p d (slot x 1)
  · apply right
    rw [beforeF (by unfold slot;omega),cell ok.2.1 (by decide)] at a
    obtain ⟨y,m,b,c⟩ := o _ ok.1 a
    apply anyOk (g:=fun z => pos (slot z 0)) (ok.2.2 y m b)
    apply posOk
    rw [beforeF (by unfold slot;omega),cell (by omega) (by decide)]
    exact c
  exact left (negOk a)


end Q7.KReach

open Wedge in
theorem p40331RestorePack (x : Nat) (hx : x<64) :
    pack (fun i : Fin 6 => x.testBit i.val) = x := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 6
  · exact pack_bit _ ⟨k,hk⟩
  · have le0 : 2^6 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 6 ≤ k by omega)
    have le : 64 ≤ 2^k := le0
    have a := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (pack_lt (fun i : Fin 6 => x.testBit i.val)) le)
    have b := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx le)
    rw [a,b]

open Wedge CertK Q7.KReach in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem p40331ReverseGeometry (z : Fin 52 → Fin 128)
  (zi : Function.Injective z)
  (za : (∀ i j, (let x := (z i).val; let y := (z j).val;
    (x/64=y/64 ∧ (x%64 ^^^ y%64) ∈ [1,2,4,8,16,32]) ∨ (x/64≠y/64 ∧ x%64=y%64)) ↔ i.val+1=j.val ∨ j.val+1=i.val))
  (z0 : (z 0).val < 64)
  (z1 : 64 ≤ (z 51).val)
  (zp : (∀ x < 64, ((∃ i, (z i).val=x) ∧ (∃ j, (z j).val=x+64)) ↔ x ∈ [0,40,48,33,34]))
  (zo : (∀ x ∈ [1,2,4,8,16,32], (∃ i, (z i).val=x+64) → ∃ y ∈ [1,2,4,8,16,32], y<x ∧ ∃ i,(z i).val=y)) :
  ∃ p : Path, ∃ t u : List Nat, Physical u t p ∧ oriented p ∧
    (∀ x,x∈u ↔ x∈([0,40,48,33,34]:List Nat)) ∧
    (∀ i, idAt p i=(z i).val+1) ∧ (∀ i,col p i=(z i).val%64) := by
  let p : Path := fun i => (((z i).val/64 == 1), fun j => ((z i).val%64).testBit j.val)
  have pc (i : Fin 52) : col p i = (z i).val%64 := by
    exact p40331RestorePack _ (Nat.mod_lt _ (by decide))
  have p0 : (p 0).1 = false := by
    change ((z 0).val/64 == 1) = false
    rw [Nat.div_eq_of_lt z0]
    rfl
  have p51 : (p 51).1 = true := by
    have h : (z 51).val/64=1 := by have k := (z 51).isLt; omega
    change ((z 51).val/64 == 1) = true
    rw [h]
    rfl
  have pl (i : Fin 52) : layer p i=(z i).val/64 := by
    have lt : (z i).val/64<2 := by have h := (z i).isLt; omega
    unfold layer
    rw [p0]
    change (if ((z i).val/64==1)=false then 0 else 1)=(z i).val/64
    by_cases h : (z i).val/64=0
    · simp [h]
    · have h1 : (z i).val/64=1 := by omega
      simp [h1]
  have idz (i : Fin 52) : idAt p i=(z i).val+1 := by
    unfold idAt CertK.slot
    rw [pc,pl]
    omega
  have good : Good p := by
    constructor
    · intro i j eq
      apply zi
      apply Fin.ext
      have c : col p i=col p j := congrArg pack (congrArg Prod.snd eq)
      have l : layer p i=layer p j := (layer_eq p i j).mpr (congrArg Prod.fst eq)
      have id : idAt p i=idAt p j := by unfold idAt;rw [c,l]
      rw [idz,idz] at id
      omega
    · intro i j
      have e : (p i).2=(p j).2 ↔ col p i=col p j :=
        ⟨fun h => congrArg pack h,fun h => pack_injective h⟩
      have leq : ((p i).1 = (p j).1) ↔ layer p i=layer p j := (layer_eq p i j).symm
      have wae : wordAdj (p i).2 (p j).2 ↔ adjacent (col p i) (col p j) := (adj_pack _ _).symm
      have neq : ((p i).1 ≠ (p j).1) ↔ layer p i≠layer p j := not_congr leq
      simp only [neq,leq,wae,e,pc,pl,adjacent,List.contains_iff_mem]
      exact za i j
  have at0 (i : Fin 52) (x : Nat) (hx : x<64) :
      (z i).val=x ↔ col p i=x ∧ layer p i=0 := by
    rw [pc,pl]
    constructor
    · intro e
      rw [e,Nat.mod_eq_of_lt hx,Nat.div_eq_of_lt hx]
      exact ⟨rfl,rfl⟩
    · rintro ⟨c,l⟩
      omega
  have at1 (i : Fin 52) (x : Nat) (hx : x<64) :
      (z i).val=x+64 ↔ col p i=x ∧ layer p i=1 := by
    rw [pc,pl]
    constructor
    · intro h
      have hm : (x+64)%64=x := by omega
      have hd : (x+64)/64=1 := by omega
      rw [h,hm,hd]
      exact ⟨rfl,rfl⟩
    · rintro ⟨c,l⟩
      omega
  have portEq (x : Nat) (hx : x<64) : Double p x ↔ x∈([0,40,48,33,34]:List Nat) := by
    rw [←zp x hx]
    constructor
    · rintro ⟨i,j,ij,ci,cj,no⟩
      have ne : layer p i ≠ layer p j := fun e => no ((layer_eq p i j).mp e)
      have li := layer_lt p i
      have lj := layer_lt p j
      by_cases e : layer p i=0
      · exact ⟨⟨i,(at0 i x hx).mpr ⟨ci,e⟩⟩,⟨j,(at1 j x hx).mpr ⟨cj,by omega⟩⟩⟩
      · exact ⟨⟨j,(at0 j x hx).mpr ⟨cj,by omega⟩⟩,⟨i,(at1 i x hx).mpr ⟨ci,by omega⟩⟩⟩
    · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
      obtain ⟨ci,li⟩ := (at0 i x hx).mp hi
      obtain ⟨cj,lj⟩ := (at1 j x hx).mp hj
      have no : (p i).1 ≠ (p j).1 := by
        intro e
        have e' := (layer_eq p i j).mpr e
        rw [li,lj] at e'
        contradiction
      have cq : (p i).2=(p j).2 := pack_injective (ci.trans cj.symm)
      rcases (good.2 i j).mp (Or.inr ⟨no,cq⟩) with e|e
      · exact ⟨i,j,e,ci,cj,no⟩
      · exact ⟨j,i,e,cj,ci,Ne.symm no⟩
  obtain ⟨t,u,h⟩ := projection p good
  have full : ∀ x,x∈u ↔ x∈([0,40,48,33,34]:List Nat) := by
    intro x
    constructor
    · intro a
      have dbl := (h.ports x).mp a
      obtain ⟨i,j,ij,ci,cj,no⟩ := dbl
      have lt := col_lt p i
      rw [ci] at lt
      exact (portEq x lt).mp ⟨i,j,ij,ci,cj,no⟩
    · intro a
      have lt : x<64 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at a;omega
      exact (h.ports x).mpr ((portEq x lt).mpr a)
  have du : u.length=5 := by
    have a := h.distinct.length_le_of_subset (show u⊆[0,40,48,33,34] from fun x hx => (full x).mp hx)
    have nd : ([0,40,48,33,34]:List Nat).Nodup := by decide
    have b := nd.length_le_of_subset (show ([0,40,48,33,34]:List Nat)⊆u from fun x hx => (full x).mpr hx)
    simp at a b
    omega
  have k : changes (p 0).1 (tailSides p 0 51 rfl)=5 := h.size.symm.trans du
  rw [k] at h
  have hv : Physical u t p := ⟨good,h,by rw [p0,p51]; decide,
    fun x hx => (h.ports x).mp ((full x).mpr ((show CertK.ports⊆[0,40,48,33,34] by decide) hx))⟩
  have ori : oriented p := by
    intro x hx w
    have bx : x<64 := by simp only [N0,List.mem_cons,List.not_mem_nil,or_false] at hx;omega
    obtain ⟨i,c,l⟩ := w
    obtain ⟨y,hy,lt,j,hj⟩ := zo x hx ⟨i,(at1 i x bx).mpr ⟨c,l⟩⟩
    have byy : y<64 := by omega
    exact ⟨y,hy,lt,j,(at0 j y byy).mp hj⟩
  exact ⟨p,t,u,hv,ori,full,idz,pc⟩

open Wedge CertK Q7.KReach in
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 32768 in
theorem p40331TotalEq (z : Fin 52 → Fin 128) {p : Path} {t u : List Nat}
    (hv : Physical u t p)
    (full : ∀ x,x∈u ↔ x∈([0,40,48,33,34]:List Nat))
    (idz : ∀ i,idAt p i=(z i).val+1)
    (pc : ∀ i,col p i=(z i).val%64) :
  let hit := fun n : Nat => ∃ i, (z i).val+1=n
  let seen := fun x : Nat => ∃ i, (z i).val%64=x
  let rk := fun n : Nat => if h : hit n then (Classical.choose h).val else 0
  let en := fun l : Nat => (z (if l=0 then 0 else 51)).val%64
  let A := fun n : Nat =>
    if n≤128 then hit n else if n≤256 then en ((n-129)/64)=(n-129)%64
    else if n≤280 then ∃ l i : Nat,l<2 ∧ i<6 ∧ 257+12*l+2*i+((en l).testBit i).toNat=n
    else if n≤344 then n-281∈[0,40,48,33,34]
    else if n≤408 then ¬seen (n-345)
    else if n≤1578 then (n-409)%18+1≤((List.range ((n-409)/18)).filter fun x => !decide (seen x)).length
    else if n≤1706 then rk (n-1578)/2%2=1
    else if n≤2090 then hit ((n-1707)%128+1) ∧ rk ((n-1707)%128+1)%3=(n-1707)/128
    else hit ((n-2091)%128+1) ∧ rk ((n-2091)%128+1)%5=(n-2091)/128
  ∀ f : Nat → Bool, (∀ n, 0<n → (f n = true ↔ A n)) →
    ∀ n, 0<n → f n=total t p u n := by
  intro hit seen rk en A f hf
  have gc (n : Nat) (hn : 0<n) (h128 : n≤128) :
      Q7.KReach.assign p n=true ↔ hit n := by
    rw [Q7.KReach.hit (show Q7.KReach.inside n from ⟨hn,h128⟩)]
    exact ⟨fun ⟨i,e⟩ => ⟨i,(idz i).symm.trans e⟩,fun ⟨i,e⟩ => ⟨i,(idz i).trans e⟩⟩
  have gg (n : Nat) (hn : 0<n) (h128 : n≤128) :
      Wedge.Glued.assign p n=true ↔ hit n := by
    rw [Wedge.Glued.hit (show Wedge.Glued.inside n from ⟨hn,h128⟩)]
    change (∃ i, Q7.KReach.idAt p i=n) ↔ hit n
    exact ⟨fun ⟨i,e⟩ => ⟨i,(idz i).symm.trans e⟩,fun ⟨i,e⟩ => ⟨i,(idz i).trans e⟩⟩
  have ec (l : Nat) : Q7.KReach.endCol p l=en l := by
    unfold Q7.KReach.endCol en
    split <;> simp_all [pc]
  have seenEq (x : Nat) : t.contains x = true ↔ seen x := by
    rw [List.contains_iff_mem,hv.sh.seen]
    exact ⟨fun ⟨i,e⟩ => ⟨i,(pc i).symm.trans e⟩,fun ⟨i,e⟩ => ⟨i,(pc i).trans e⟩⟩
  have cSeen (x : Nat) : t.contains x = decide (seen x) := by
    have h : t.contains x=true ↔ decide (seen x)=true := by rw [decide_eq_true_eq];exact seenEq x
    cases a : t.contains x <;> cases b : decide (seen x) <;> simp_all
  have rankEq (x : Nat) : Wedge.Glued.rank p x=rk x := by
    have eq : (∃ i, Wedge.Glued.idAt p i=x) ↔ hit x := by
      constructor
      · rintro ⟨i,h⟩
        have q : Q7.KReach.idAt p i=x := h
        exact ⟨i,(idz i).symm.trans q⟩
      · rintro ⟨i,h⟩
        have q : Q7.KReach.idAt p i=x := (idz i).trans h
        exact ⟨i,q⟩
    unfold Wedge.Glued.rank rk
    by_cases h : ∃ i, Wedge.Glued.idAt p i=x
    · have g : hit x := eq.mp h
      rw [dif_pos h,dif_pos g]
      have a : Q7.KReach.idAt p (Classical.choose h)=x := Classical.choose_spec h
      have b : Q7.KReach.idAt p (Classical.choose g)=x := (idz _).trans (Classical.choose_spec g)
      exact congrArg Fin.val (Q7.KReach.inj hv (a.trans b.symm))
    · rw [dif_neg h,dif_neg (fun g => h (eq.mpr g))]
  have missEq (x : Nat) :
      Wedge.Glued.miss t x = ((List.range x).filter fun y => !decide (seen y)).length := by
    unfold Wedge.Glued.miss
    have h : (fun y => !t.contains y)=(fun y => !decide (seen y)) := by
      funext y
      rw [cSeen]
    rw [h]
  have aEq (n : Nat) (hn : 0<n) : A n ↔ total t p u n=true := by
    by_cases h128 : n≤128
    · simp only [A,if_pos h128]
      rw [beforeF (by omega)]
      exact (gc n hn h128).symm
    · by_cases h256 : n≤256
      · simp only [A,if_neg h128,if_pos h256]
        rw [beforeF (by omega)]
        unfold Q7.KReach.assign
        simp only [if_neg h128,if_pos h256,decide_eq_true_eq,ec]
      · by_cases h280 : n≤280
        · simp only [A,if_neg h128,if_neg h256,if_pos h280]
          rw [beforeF h280]
          classical
          unfold Q7.KReach.assign
          rw [decide_eq_true_eq,if_neg h128,if_neg h256]
          simp only [CertK.digit,ec]
        · by_cases h344 : n≤344
          · simp only [A,if_neg h128,if_neg h256,if_neg h280,if_pos h344]
            rw [small _ (by omega)]
            unfold Wedge.Glued.counter Q7.KReach.start
            simp only [if_pos h344,if_neg h280,decide_eq_true_eq,full]
          · by_cases h408 : n≤408
            · simp only [A,if_neg h128,if_neg h256,if_neg h280,if_neg h344,if_pos h408]
              rw [small _ (by omega)]
              unfold Wedge.Glued.counter
              simp only [if_neg h344,if_pos h408,cSeen,Bool.not_eq_true',decide_eq_false_iff_not]
            · by_cases h1578 : n≤1578
              · simp only [A,if_neg h128,if_neg h256,if_neg h280,if_neg h344,if_neg h408,if_pos h1578]
                rw [small _ h1578]
                unfold Wedge.Glued.counter
                simp only [if_neg h344,if_neg h408,decide_eq_true_eq,missEq]
              · by_cases h1706 : n≤1706
                · simp only [A,if_neg h128,if_neg h256,if_neg h280,if_neg h344,if_neg h408,if_neg h1578,if_pos h1706]
                  unfold total Wedge.Glued.extend Q7.KReach.middle Wedge.Glued.phase
                  simp only [if_pos h1706,if_neg h1578,decide_eq_true_eq,rankEq]
                · by_cases h2090 : n≤2090
                  · simp only [A,if_neg h128,if_neg h256,if_neg h280,if_neg h344,if_neg h408,if_neg h1578,if_neg h1706,if_pos h2090]
                    unfold total Wedge.Glued.extend Wedge.Glued.fill Wedge.Glued.label
                    have b : n≤1706+384 := h2090
                    simp only [if_neg h1706,if_pos b,decide_eq_true_eq,rankEq]
                    have e : n-1706-1=n-1707 := by omega
                    rw [e]
                    have v := Nat.mod_lt (n-1707) (show 0<128 by decide)
                    rw [gg ((n-1707)%128+1) (by omega) (by omega)]
                  · simp only [A,if_neg h128,if_neg h256,if_neg h280,if_neg h344,if_neg h408,if_neg h1578,if_neg h1706,if_neg h2090]
                    unfold total Wedge.Glued.extend Wedge.Glued.fill Wedge.Glued.label
                    have b : ¬n≤1706+384 := h2090
                    simp only [if_neg h1706,if_neg b,decide_eq_true_eq,rankEq]
                    have e : n-(1706+384)-1=n-2091 := by omega
                    rw [e]
                    have v := Nat.mod_lt (n-2091) (show 0<128 by decide)
                    rw [gg ((n-2091)%128+1) (by omega) (by omega)]
  intro n hn
  have h : f n=true ↔ total t p u n=true := (hf n hn).trans (aEq n hn)
  cases e : f n <;> cases g : total t p u n <;> simp_all

namespace Q7.KReach
open Wedge CertK
variable {p : Path} {d t : List Nat} (h : Physical d t p)
include h in
theorem mustExit (S : Nat → Prop)
    (a : ∃ i, S (idAt p i)) (b : ∃ i, ¬ S (idAt p i)) :
    ∃ i j, S (idAt p i) ∧ ¬ S (idAt p j) ∧ near (idAt p i) (idAt p j) := by
  apply Classical.byContradiction
  intro no
  have same (i j : Fin 52) (e : i.val + 1 = j.val) : S (idAt p i) ↔ S (idAt p j) := by
    constructor
    · intro mem
      exact Classical.byContradiction fun n => no ⟨i,j,mem,n,(edge h _ _).mpr (.inl e)⟩
    · intro mem
      exact Classical.byContradiction fun n => no ⟨j,i,mem,n,(edge h _ _).mpr (.inr e)⟩
  have flat (n : Nat) (l : n < 52) : S (idAt p 0) ↔ S (idAt p ⟨n,l⟩) := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => exact (ih (by omega)).trans (same ⟨n,by omega⟩ _ rfl)
  obtain ⟨i,si⟩ := a
  obtain ⟨j,sj⟩ := b
  exact sj ((flat j.val j.isLt).mp ((flat i.val i.isLt).mpr si))
include h in
theorem leavePort (x : Nat) (a : x ∈ d) (ys : List Nat)
    (cover : ∀ v : Fin 128, project (v.val+1) ≠ x →
      (near (slot x 0) (v.val+1) ∨ near (slot x 1) (v.val+1)) → v.val+1 ∈ ys) :
    Valid (total t p d) (lits pos ys) := by
  have z : ∃ i, project (idAt p i) = x := by
    obtain ⟨i,_,_,e,_⟩ := (h.sh.ports x).mp a
    exact ⟨i,(proj p i).trans e⟩
  have out : ∃ i, project (idAt p i) ≠ x := by
    by_cases eq : x = 0
    · obtain ⟨i,_,_,e,_⟩ := (h.sh.ports 40).mp (h.sub (by decide))
      exact ⟨i,by rw [proj,e,eq]; decide⟩
    obtain ⟨i,_,_,e,_⟩ := (h.sh.ports 0).mp (h.sub (by decide))
    exact ⟨i,by rw [proj,e];exact Ne.symm eq⟩
  obtain ⟨i,j,u,v,b⟩ := mustExit h (fun y => project y = x) z out
  have l := bounds p j
  unfold inside at l
  have e : idAt p i = slot x (sheet (idAt p i)) := by rw [←u,inv (bounds _ _)]
  rw [e] at b
  have w := layer_lt p i
  rw [←side] at w
  have mem : idAt p j ∈ ys := by
    have q := cover ⟨idAt p j - 1,by omega⟩
    simp only [Nat.sub_add_cancel l.1] at q
    apply q v
    rcases (show sheet (idAt p i) = 0 ∨ sheet (idAt p i) = 1 by omega) with c|c
    · exact .inl (by rw [←c];exact b)
    exact .inr (by rw [←c];exact b)
  apply anyOk (g:=pos) mem
  apply posOk
  rw [beforeF (by omega)]
  exact (hit (bounds _ _)).mpr ⟨j,rfl⟩

end Q7.KReach

namespace P40331RootRange
open Q7.KReach CertK Wedge

def code0 : List Nat := [0x3, 0x83, 0x53, 0xd3, 0x63, 0xe3, 0x45, 0xc5, 0x42002000c004, 0x42003000c004, 0x42005000c004, 0x42009000c004, 0x420030010004, 0x420050010004, 0x420090010004, 0x420050018004, 0x420090018004, 0x420090028004, 0x81810c046013005801c00a004, 0x406104, 0x40c204, 0x40e104, 0x414208, 0x416104, 0x41c20c, 0x424210, 0x42c214, 0x434218, 0x23002800c004, 0x23003800c004, 0x23005800c004, 0x23009800c004]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq0 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (0+i.val) = code0[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid0 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (0+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq0 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(portPin h 0 0 (sub (by decide)) (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(portPin h 0 1 (sub (by decide)) (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(portPin h 40 0 (sub (by decide)) (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(portPin h 40 1 (sub (by decide)) (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(portPin h 48 0 (sub (by decide)) (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(portPin h 48 1 (sub (by decide)) (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(portPin h 33 0 (sub (by decide)) (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(portPin h 33 1 (sub (by decide)) (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 65] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 5, 65] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 9, 65] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [2, 17, 65] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 5, 65] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 9, 65] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [3, 17, 65] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [5, 9, 65] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [5, 17, 65] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 1 [9, 17, 65] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 1 [2, 3, 5, 9, 17, 33] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(conC h (total t) (fun {_ _} b => beforeF b) 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 0 0 2 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 4, 34] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 6, 34] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 10, 34] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 2 [1, 18, 34] (by decide)),by decide,by decide⟩

def code32 : List Nat := [0x240028010004, 0x240040010004, 0x240060010004, 0x2400a0010004, 0x15006802400a, 0x84822409202900c802800e005, 0x848224092029008802800e005, 0x848224092019008802800e005, 0x11006802400a, 0x1900a802400a, 0x1d00a803400a, 0x40a10a, 0x41210a, 0x41610a, 0x41e10a, 0x42610a, 0x42e10a, 0x80038018004, 0xe0038018004, 0x160038018004, 0x260038018004, 0xe0040018004, 0x160040018004, 0x260040018004, 0x160070018004, 0x260070018004, 0x2600b0018004, 0x85822c09602b00d803c01a00c, 0x40610c, 0x40e10c, 0x41a10c, 0x41e10c]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq32 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (32+i.val) = code32[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid32 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (32+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq32 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [4, 1, 35] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 7, 35] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 11, 35] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 3 [1, 19, 35] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 4 [8, 12, 20] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 12, 20, 36, 68] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 20, 36, 68] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 4 [3, 2, 8, 12, 36, 68] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 12, 16] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 8, 20, 24] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [4, 12, 20, 28] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 2 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 3 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 4 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 3 0 5 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 7, 1] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 13] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 21] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [6, 1, 37] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 13] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 21] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [7, 1, 37] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 21] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 13, 37] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 5 [1, 21, 37] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 5 [6, 7, 13, 21, 37, 69] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 4 0 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 4 0 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 4 0 2 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 4 0 3 (by decide)),by decide,by decide⟩

def code64 : List Nat := [0x42610c, 0x42e10c, 0xf004801c00c, 0x17004801c00c, 0x27004801c00c, 0x17007801c00c, 0x27007801c00c, 0x2700b801c00c, 0x17007802400e, 0x27007802400e, 0x2700b802400e, 0x2700b803c00e, 0x86823409a02d00e804401c005, 0x86823409a02d00e8038016005, 0x86823409a02d0088038016005, 0x86823409a01d0088038016005, 0x86823405a01d0088038016005, 0x11007802400e, 0x1900b802400e, 0x1f00b803c00e, 0x40a10e, 0x40e10e, 0x41a10e, 0x41e10e, 0x42610e, 0x42e10e, 0x10004802000c, 0x18004802000c, 0x28004802000c, 0x180080024010, 0x280080024010, 0x2800c0024010]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq64 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (64+i.val) = code64[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid64 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (64+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq64 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 4 0 4 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 4 0 5 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 14] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 22] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 38] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [5, 14, 22] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [5, 14, 38] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [5, 22, 38] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 22] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 14, 38] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [8, 22, 38] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 6 [14, 22, 38] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [8, 2, 14, 22, 38, 70] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 2, 14, 22, 38, 70] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 22, 38, 70] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 38, 70] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 6 [5, 8, 2, 14, 22, 70] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [6, 8, 14, 16] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [6, 8, 22, 24] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [6, 14, 22, 30] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 2 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 3 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 4 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 5 0 5 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 15] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 23] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 39] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 23] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 15, 39] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [8, 23, 39] (by decide)),by decide,by decide⟩

def code96 : List Nat := [0x18008002000c, 0x28008002000c, 0x2800c002000c, 0x2800c0040010, 0x87823c09e02f00f8040016007, 0x87823c09e02f00f8044020007, 0x87823c09e02f0088040016007, 0x87823c09e01f0088040016007, 0x87823c05e01f0088040016007, 0x110080024010, 0x1900c0024010, 0x2000c0040010, 0x406110, 0x412110, 0x41a110, 0x41e110, 0x426110, 0x42e110, 0x9004001c00a, 0x11004802000e, 0x19004802000e, 0x29004802000e, 0x11004802000a, 0x19004802000a, 0x29004802000a, 0x190088024010, 0x290088024010, 0x2900c8024010, 0x11004801c00a, 0x19004801c00a, 0x29004801c00a, 0x19008802400e]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq96 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (96+i.val) = code96[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid96 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (96+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq96 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [5, 15, 23] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [5, 15, 39] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [5, 23, 39] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 7 [15, 23, 39] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [5, 3, 15, 23, 39, 71] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 3, 15, 23, 39, 71] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 23, 39, 71] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 39, 71] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 7 [8, 5, 3, 15, 23, 71] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 15, 16] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 8, 23, 24] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [7, 15, 23, 31] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 2 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 3 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 4 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 6 0 5 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 24] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 40] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 24] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 40] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 24] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 16, 40] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [7, 24, 40] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 24] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 40] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 24] (by decide)),by decide,by decide⟩

def code128 : List Nat := [0x29008802400e, 0x2900c802400e, 0x19008802400a, 0x29008802400a, 0x2900c802400a, 0x2900c8044012, 0x8882440a2031010804801a009, 0x8882440a2031010804801e009, 0x8882440a2031010804801e00d, 0x8882440a2031009003c01a009, 0x8882440a2021009003c01a009, 0x888244062021009003c01a009, 0x888144062021009003c01a009, 0x2100c8044012, 0x310148044012, 0x390148064012, 0x40a112, 0x412112, 0x41a112, 0x41e112, 0x426112, 0x42e112, 0x2a0058028004, 0x2a0060028004, 0x2a0070028004, 0x2a00d0028004, 0x1b0078034016, 0x8a82540aa03500e8058026005, 0x8a82540aa03500c8058026005, 0x8a82540aa01d00c8058026005, 0x110078034016, 0x1d00d8034016]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq128 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (128+i.val) = code128[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid128 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (128+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq128 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 16, 40] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [6, 24, 40] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 24] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 16, 40] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [4, 24, 40] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 8 [16, 24, 40] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [6, 4, 16, 24, 40, 72] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 4, 16, 24, 40, 72] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 16, 24, 40, 72] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 24, 40, 72] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 40, 72] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 72] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 8 [7, 6, 4, 16, 24, 40] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 24, 32] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 16, 40, 48] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [8, 24, 40, 56] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 2 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 3 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 4 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 7 0 5 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [10, 1, 41] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [11, 1, 41] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [13, 1, 41] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 9 [1, 25, 41] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 10 [12, 14, 26] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 14, 2, 26, 42, 74] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 2, 26, 42, 74] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 10 [9, 12, 14, 2, 42, 74] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 14, 16] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 12, 26, 28] (by decide)),by decide,by decide⟩

def code160 : List Nat := [0x1f00d803c016, 0x40a116, 0x40e116, 0x416116, 0x422116, 0x426116, 0x42e116, 0x1c0080034018, 0x8b825c0ae03700f8060026007, 0x8b825c0ae03700c8060026007, 0x8b825c0ae01f00c8060026007, 0x110080034018, 0x1d00e0034018, 0x2000e0040018, 0x406118, 0x412118, 0x416118, 0x422118, 0x426118, 0x42e118, 0x110068030016, 0xd006002c00a, 0x1d0068030016, 0x2d0068030016, 0x2d0088034018, 0x1d006803000a, 0x2d006803000a, 0x2d00e8034018, 0x11006802c00a, 0x2d0088034016, 0x1d006802c00a, 0x2d006802c00a]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq160 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (160+i.val) = code160[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid160 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (160+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq160 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [10, 14, 26, 30] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 2 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 3 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 4 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 9 0 5 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 11 [12, 15, 27] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [9, 15, 3, 27, 43, 75] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 3, 27, 43, 75] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 11 [12, 9, 15, 3, 43, 75] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 15, 16] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 12, 27, 28] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [11, 15, 27, 31] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 2 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 3 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 4 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 10 0 5 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 28] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 44] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 44] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 28] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 4, 44] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [11, 28, 44] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 44] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 28] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 4, 44] (by decide)),by decide,by decide⟩

def code192 : List Nat := [0x2d00e8034016, 0x2d008803400a, 0x2d00e804401a, 0x2d00e803400a, 0x8c82640b2039010806802a009, 0x8c82640b2039010806802e009, 0x8c82640b203900d005c02a009, 0x8c82640b2039010806802e015, 0x8c82640b202100d005c02a009, 0x8c826407202100d005c02a009, 0x8c816407202100d005c02a009, 0x2100e804401a, 0x31016804401a, 0x3d016807401a, 0x40a11a, 0x41211a, 0x41611a, 0x42211a, 0x42611a, 0x42e11a, 0x10007803800c, 0x1e008003c01c, 0x2e008003c01c, 0x1e007803800c, 0x2e007803800c, 0x2e00f003c01c, 0x1e008003800c, 0x2e008003800c, 0x2e00f004001c, 0x2e00f003800c, 0x8d826c0b603b00f807002600b, 0x8d826c0b603b00e807002600b]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq192 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (192+i.val) = code192[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid192 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (192+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq192 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [10, 28, 44] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 4, 44] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [16, 28, 44] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 12 [4, 28, 44] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [10, 16, 4, 28, 44, 76] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 16, 4, 28, 44, 76] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 4, 28, 44, 76] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 28, 44, 76] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 44, 76] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 76] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 12 [11, 10, 16, 4, 28, 44] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 28, 32] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 16, 44, 48] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [12, 28, 44, 60] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 2 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 3 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 4 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 11 0 5 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 5] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 29] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 45] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 29] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 5, 45] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [14, 29, 45] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 29] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 5, 45] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [15, 29, 45] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 13 [5, 29, 45] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [15, 9, 5, 29, 45, 77] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 9, 5, 29, 45, 77] (by decide)),by decide,by decide⟩

def code224 : List Nat := [0x8d826c0b603b00f8074038013, 0x8d826c0b601f00e807002600b, 0x8d826c07601f00e807002600b, 0x11008003c01c, 0x1f00f003c01c, 0x2000f004001c, 0x40611c, 0x40e11c, 0x41a11c, 0x42211c, 0x42611c, 0x42e11c, 0x110078038016, 0x11007803800e, 0x1f008803c01c, 0x2f008803c01c, 0xf007002c00e, 0x1f0078038016, 0x2f0078038016, 0x1f007803800e, 0x2f007803800e, 0x2f00f803c01c, 0x11007802c00e, 0x2f008803c016, 0x1f008803c00e, 0x2f008803c00e, 0x2f00f804401e, 0x1f007802c00e, 0x2f007802c00e, 0x2f00f803c016, 0x2f00f803c00e, 0x8e82740ba03d010807802a00d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq224 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (224+i.val) = code224[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid224 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (224+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq224 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 29, 45, 77] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 45, 77] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 13 [14, 15, 9, 5, 29, 77] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 15, 16] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [13, 14, 29, 30] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [13, 15, 29, 31] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 2 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 3 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 4 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 12 0 5 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 30] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 46] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 30] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 46] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 30] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 6, 46] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [13, 30, 46] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 46] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [16, 6, 30] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [16, 6, 46] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [16, 30, 46] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [10, 6, 30] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [10, 6, 46] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [10, 30, 46] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 14 [6, 30, 46] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [16, 10, 6, 30, 46, 78] (by decide)),by decide,by decide⟩

def code256 : List Nat := [0x8e82740ba03d00f006c02a00d, 0x8e82740ba03d010807803600d, 0x8e82740ba03d0108078036015, 0x8e82740ba02100f006c02a00d, 0x8e827407a02100f006c02a00d, 0x2100f804401e, 0x31017804401e, 0x3f017807c01e, 0x40a11e, 0x40e11e, 0x41a11e, 0x42211e, 0x42611e, 0x42e11e, 0x110080038018, 0x110080038010, 0x20008804001c, 0x30008804001c, 0x110080030010, 0x200088040018, 0x300088040018, 0x200088040010, 0x300088040010, 0x300100044020, 0x100070030010, 0x200080038018, 0x300080038018, 0x200080038010, 0x300080038010, 0x30010004001c, 0x200080030010, 0x300080030010]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq256 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (256+i.val) = code256[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid256 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (256+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq256 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [13, 10, 6, 30, 46, 78] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 6, 30, 46, 78] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10, 30, 46, 78] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10, 6, 46, 78] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 14 [13, 16, 10, 6, 30, 78] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [14, 16, 30, 32] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [14, 16, 46, 48] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [14, 30, 46, 62] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 2 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 3 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 4 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 13 0 5 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 31] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 47] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 31] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 47] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 7, 31] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 7, 47] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [16, 31, 47] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 31] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 47] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 31] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 7, 47] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [13, 31, 47] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [11, 7, 31] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [11, 7, 47] (by decide)),by decide,by decide⟩

def code288 : List Nat := [0x300100040018, 0x300100040010, 0x8f827c0be03f010006c02e00f, 0x8f827c0be03f010808002e00f, 0x8f827c0be03f010808003600f, 0x8f827c0be03f0108080036017, 0x8f827c0be021010006c02e00f, 0x8f827c07e021010006c02e00f, 0x8f817c07e021010006c02e00f, 0x210100044020, 0x310180044020, 0x400180080020, 0x406120, 0x412120, 0x41a120, 0x422120, 0x426120, 0x42e120, 0x11008003c01a, 0x11008003c012, 0x21008804001e, 0x31008804001e, 0x110080034012, 0x21008804001a, 0x31008804001a, 0x210088040012, 0x310088040012, 0x310108044020, 0x110078034012, 0x21008803c01a, 0x31008803c01a, 0x21008803c012]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq288 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (288+i.val) = code288[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid288 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (288+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq288 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [11, 31, 47] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 15 [7, 31, 47] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [13, 11, 7, 31, 47, 79] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 11, 7, 31, 47, 79] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 7, 31, 47, 79] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11, 31, 47, 79] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11, 7, 47, 79] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11, 7, 31, 79] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 15 [16, 13, 11, 7, 31, 47] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [15, 16, 31, 32] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [15, 16, 47, 48] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [15, 31, 47, 63] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 2 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 3 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 4 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 14 0 5 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 32] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 48] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 32] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 48] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 32] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 8, 48] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [15, 32, 48] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 32] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 48] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 32] (by decide)),by decide,by decide⟩

def code320 : List Nat := [0x31008803c012, 0x31010804401e, 0x210088034012, 0x310088034012, 0x31010804401a, 0x310108044012, 0x9082840c20410110074032011, 0x9082840c2041011007c032011, 0x9082840c2041011007c03a011, 0x9082840c2041011007c03a019, 0x9082840c202200f8074032011, 0x90828408202200f8074032011, 0x410188084022, 0x40a122, 0x412122, 0x41a122, 0x422122, 0x426122, 0x42e122, 0x320098048004, 0x3200a0048004, 0x3200b0048004, 0x3200d0048004, 0x1b00b8054026, 0x9282940ca0350168098046005, 0x9282940ca0350148098046005, 0x9282940ca02d0148098046005, 0x1900b8054026, 0x1d00d8054026, 0x1f00d805c026, 0x40a126, 0x40e126]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq320 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (320+i.val) = code320[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid320 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (320+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq320 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 8, 48] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [14, 32, 48] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 32] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 8, 48] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [12, 32, 48] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 16 [8, 32, 48] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [14, 12, 8, 32, 48, 80] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 12, 8, 32, 48, 80] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 8, 32, 48, 80] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 32, 48, 80] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 48, 80] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 16 [15, 14, 12, 8, 32, 80] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [16, 32, 48, 64] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 2 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 3 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 4 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 15 0 5 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [18, 1, 49] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [19, 1, 49] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [21, 1, 49] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 17 [25, 1, 49] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 18 [20, 22, 26] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 22, 26, 2, 50, 82] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 26, 2, 50, 82] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 18 [17, 20, 22, 2, 50, 82] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [18, 20, 22, 24] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [18, 20, 26, 28] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [18, 22, 26, 30] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 1 (by decide)),by decide,by decide⟩

def code352 : List Nat := [0x416126, 0x41e126, 0x42a126, 0x42e126, 0x1c00c0054028, 0x93829c0ce03701780a0046007, 0x93829c0ce03701480a0046007, 0x93829c0ce02f01480a0046007, 0x1900c0054028, 0x1d00e0054028, 0x2000e0060028, 0x406128, 0x412128, 0x416128, 0x41e128, 0x42a128, 0x42e128, 0x1900a8050026, 0x1d00a8050026, 0x1500a004c00a, 0x3500a8050026, 0x3500c8054028, 0x1d00a805000a, 0x3500e8054028, 0x3500a805000a, 0x1900a804c00a, 0x3500c8054026, 0x1d00a804c00a, 0x3500e8054026, 0x3500a804c00a, 0x3500e806402a, 0x3500c805400a]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq352 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (352+i.val) = code352[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid352 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (352+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq352 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 2 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 3 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 4 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 17 0 5 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 19 [20, 23, 27] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [17, 23, 27, 3, 51, 83] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 27, 3, 51, 83] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 19 [20, 17, 23, 3, 51, 83] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 23, 24] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 20, 27, 28] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [19, 23, 27, 31] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 2 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 3 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 4 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 18 0 5 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 4] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 52] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 52] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 4] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 28, 52] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [19, 4, 52] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 4] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 52] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 4] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 28, 52] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [18, 4, 52] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [24, 28, 52] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [24, 4, 52] (by decide)),by decide,by decide⟩

def code384 : List Nat := [0x3500e805400a, 0x9482a40d203901880a804a009, 0x9482a40d203901880a804e009, 0x9482a40d2039015009c04a009, 0x9482a40d2031015009c04a009, 0x9482a40d203901880a804e025, 0x9482a4072031015009c04a009, 0x9481a4072031015009c04a009, 0x2100e806402a, 0x3901a806402a, 0x3d01a807402a, 0x40a12a, 0x41212a, 0x41612a, 0x41e12a, 0x42a12a, 0x42e12a, 0x1e00c005c02c, 0x1800b805800c, 0x3600c005c02c, 0x1e00b805800c, 0x3600f005c02c, 0x3600b805800c, 0x1e00c005800c, 0x3600f006002c, 0x3600c005800c, 0x3600f005800c, 0x9582ac0d603b01780b004600b, 0x9582ac0d603b01680b004600b, 0x9582ac0d602f01680b004600b, 0x9582ac0d603b01780b4058023, 0x9582ac07602f01680b004600b]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq384 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (384+i.val) = code384[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid384 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (384+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq384 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 20 [28, 4, 52] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [18, 24, 28, 4, 52, 84] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 24, 28, 4, 52, 84] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 28, 4, 52, 84] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 4, 52, 84] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 52, 84] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 84] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 20 [19, 18, 24, 28, 4, 52] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 24, 28, 32] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 24, 52, 56] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [20, 28, 52, 60] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 2 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 3 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 4 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 19 0 5 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 29] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 5] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 53] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 5] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 29, 53] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [22, 5, 53] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [23, 29, 5] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [23, 29, 53] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [23, 5, 53] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 21 [29, 5, 53] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [23, 17, 29, 5, 53, 85] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [22, 17, 29, 5, 53, 85] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 17, 5, 53, 85] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 17, 29, 53, 85] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 21 [22, 23, 17, 29, 5, 85] (by decide)),by decide,by decide⟩

def code416 : List Nat := [0x1900c005c02c, 0x1f00f005c02c, 0x2000f006002c, 0x40612c, 0x40e12c, 0x41a12c, 0x41e12c, 0x42a12c, 0x42e12c, 0x1900b8058026, 0x1f00c805c02c, 0x1900b805800e, 0x3700c805c02c, 0x1f00b8058026, 0x1700b004c00e, 0x3700b8058026, 0x1f00b805800e, 0x3700f805c02c, 0x3700b805800e, 0x1f00c805c026, 0x1900b804c00e, 0x3700c805c026, 0x1f00c805c00e, 0x3700f806402e, 0x3700c805c00e, 0x1f00b804c00e, 0x3700f805c026, 0x3700b804c00e, 0x3700f805c00e, 0x9682b40da03d01880b804a00d, 0x9682b40da03d01700ac04a00d, 0x9682b40da03d01880b805600d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq416 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (416+i.val) = code416[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid416 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (416+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq416 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 23, 24] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [21, 22, 29, 30] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [21, 23, 29, 31] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 2 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 3 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 4 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 20 0 5 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 6] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 54] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 30] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 6] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 54] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 6] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 30, 54] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [21, 6, 54] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 6] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 54] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 6] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 30, 54] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [24, 6, 54] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 6] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 30, 54] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [18, 6, 54] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 22 [30, 6, 54] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [24, 18, 30, 6, 54, 86] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 18, 30, 6, 54, 86] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 30, 6, 54, 86] (by decide)),by decide,by decide⟩

def code448 : List Nat := [0x9682b40da03101700ac04a00d, 0x9682b40da03d01880b8056025, 0x9682b407a03101700ac04a00d, 0x2100f806402e, 0x3901b806402e, 0x3f01b807c02e, 0x40a12e, 0x40e12e, 0x41a12e, 0x41e12e, 0x42a12e, 0x42e12e, 0x1900c0058028, 0x2000c806002c, 0x1900c0058010, 0x3800c806002c, 0x2000c8060028, 0x1900c0050010, 0x3800c8060028, 0x2000c8060010, 0x380100064030, 0x3800c8060010, 0x2000c0058028, 0x1800b0050010, 0x3800c0058028, 0x2000c0058010, 0x38010006002c, 0x3800c0058010, 0x2000c0050010, 0x380100060028, 0x3800c0050010, 0x380100060010]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq448 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (448+i.val) = code448[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid448 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (448+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq448 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 6, 54, 86] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 54, 86] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 22 [21, 24, 18, 30, 6, 86] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 30, 32] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [22, 24, 54, 56] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [22, 30, 54, 62] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 2 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 3 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 4 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 21 0 5 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 7] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 55] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 7] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 55] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 7] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 31, 55] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [24, 7, 55] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 7] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 55] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 7] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 31, 55] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [21, 7, 55] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 7] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 31, 55] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [19, 7, 55] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 23 [31, 7, 55] (by decide)),by decide,by decide⟩

def code480 : List Nat := [0x9782bc0de03f01800ac04e00f, 0x9782bc0de03f01880c004e00f, 0x9782bc0de03f01880c005600f, 0x9782bc0de03101800ac04e00f, 0x9782bc0de03f01880c0056027, 0x9782bc07e03101800ac04e00f, 0x9781bc07e03101800ac04e00f, 0x210100064030, 0x3901c0064030, 0x4001c0080030, 0x406130, 0x412130, 0x41a130, 0x41e130, 0x42a130, 0x42e130, 0x1900c005c02a, 0x2100c806002e, 0x1900c005c012, 0x3900c806002e, 0x2100c806002a, 0x1900c0054012, 0x3900c806002a, 0x2100c8060012, 0x390108064030, 0x3900c8060012, 0x2100c805c02a, 0x1900b8054012, 0x3900c805c02a, 0x2100c805c012, 0x39010806402e, 0x3900c805c012]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq480 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (480+i.val) = code480[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid480 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (480+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq480 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [21, 19, 31, 7, 55, 87] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 19, 31, 7, 55, 87] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 31, 7, 55, 87] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 7, 55, 87] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 55, 87] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 87] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 23 [24, 21, 19, 31, 7, 55] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 24, 31, 32] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 24, 55, 56] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [23, 31, 55, 63] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 2 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 3 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 4 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 22 0 5 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 8] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 56] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 8] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 56] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 32, 8] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 32, 56] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [23, 8, 56] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 8] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 56] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 8] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 32, 56] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [22, 8, 56] (by decide)),by decide,by decide⟩

def code512 : List Nat := [0x2100c8054012, 0x39010806402a, 0x3900c8054012, 0x390108064012, 0x9882c40e204101900b4052011, 0x9882c40e204101900bc052011, 0x9882c40e204101900bc05a011, 0x9882c40e203201780b4052011, 0x9882c40e204101900bc05a029, 0x9882c408203201780b4052011, 0x4101c8084032, 0x40a132, 0x412132, 0x41a132, 0x41e132, 0x42a132, 0x42e132, 0x1e00e006c034, 0x9982cc0e603b01b80d0046013, 0x9982cc0e603b01a80d0046013, 0x9982cc0e603701a80d0046013, 0x1d00e006c034, 0x1f00f006c034, 0x2000f0070034, 0x406134, 0x40e134, 0x416134, 0x422134, 0x42a134, 0x42e134, 0x1f00e806c034, 0x1d00d8068026]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq512 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (512+i.val) = code512[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid512 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (512+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq512 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [20, 32, 8] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [20, 32, 56] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [20, 8, 56] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 24 [32, 8, 56] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 24 [22, 20, 32, 8, 56, 88] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 24 [23, 20, 32, 8, 56, 88] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 32, 8, 56, 88] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20, 8, 56, 88] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20, 32, 56, 88] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 24 [23, 22, 20, 32, 8, 88] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [24, 32, 56, 64] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 23 0 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 23 0 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 23 0 2 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 23 0 3 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 23 0 4 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 23 0 5 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 29] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [27, 29, 17, 9, 57, 89] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 29, 17, 9, 57, 89] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 25 [26, 27, 17, 9, 57, 89] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 27, 28] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 26, 29, 30] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [25, 27, 29, 31] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 2 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 3 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 4 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 24 0 5 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18] (by decide)),by decide,by decide⟩

def code544 : List Nat := [0x1d00d8068016, 0x3b00e806c034, 0x1f00d8068026, 0x1f00d8068016, 0x3b00f806c034, 0x1b00d004c016, 0x3b00d8068026, 0x3b00d8068016, 0x1f00e806c026, 0x1d00d804c016, 0x3b00e806c026, 0x3b00e806c016, 0x1f00d804c016, 0x3b00f806c026, 0x3b00d804c016, 0x9a82d40ea03d01c80d804a015, 0x9a82d40ea03d01b00cc04a015, 0x9a82d40ea03901b00cc04a015, 0x9a82d40ea03d01c80d8066015, 0x9a82d40ea03d01c80d8066025, 0x9a82d407a03901b00cc04a015, 0x2100f8074036, 0x3d01d8074036, 0x3f01d807c036, 0x40a136, 0x40e136, 0x416136, 0x422136, 0x42a136, 0x42e136, 0x1d00e0068028, 0x1d00e0068018]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq544 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (544+i.val) = code544[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid544 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (544+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq544 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 10] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 58] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 10] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 58] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 10] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 18, 58] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [25, 10, 58] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 10] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 18, 58] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [28, 10, 58] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [30, 18, 10] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [30, 18, 58] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 26 [18, 10, 58] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [28, 30, 18, 10, 58, 90] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 30, 18, 10, 58, 90] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 18, 10, 58, 90] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 10, 58, 90] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 58, 90] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 26 [25, 28, 30, 18, 10, 90] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 30, 32] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 28, 58, 60] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [26, 30, 58, 62] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 2 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 3 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 4 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 25 0 5 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 11] (by decide)),by decide,by decide⟩

def code576 : List Nat := [0x3c00e8070034, 0x1d00e0050018, 0x3c00e8070028, 0x3c00e8070018, 0x2000e0068028, 0x2000e0068018, 0x3c0100070034, 0x1c00d0050018, 0x3c00e0068028, 0x3c00e0068018, 0x2000e0050018, 0x3c0100070028, 0x3c0100070018, 0x3c00e0050018, 0x9b82dc0ee03f01c00cc04e017, 0x9b82dc0ee03f01c80e004e017, 0x9b82dc0ee03901c00cc04e017, 0x9b82dc0ee03f01c80e0066017, 0x9b82dc0ee03f01c80e0066027, 0x9b82dc07e03901c00cc04e017, 0x9b81dc07e03901c00cc04e017, 0x210100074038, 0x3d01e0074038, 0x4001e0080038, 0x406138, 0x412138, 0x416138, 0x422138, 0x42a138, 0x42e138, 0x2100e8070036, 0x1d00e006c02a]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq576 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (576+i.val) = code576[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid576 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (576+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq576 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 59] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 19, 11] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 19, 59] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [28, 11, 59] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 11] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 59] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 11] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 19, 59] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [25, 11, 59] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 11] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 19, 59] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [31, 11, 59] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 27 [19, 11, 59] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [25, 31, 19, 11, 59, 91] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 31, 19, 11, 59, 91] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 19, 11, 59, 91] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 11, 59, 91] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 59, 91] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 91] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 27 [28, 25, 31, 19, 11, 59] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 31, 32] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 28, 59, 60] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [27, 31, 59, 63] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 2 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 3 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 4 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 26 0 5 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20] (by decide)),by decide,by decide⟩

def code608 : List Nat := [0x1d00e006c01a, 0x3d00e8070036, 0x2100e807002a, 0x2100e807001a, 0x3d0108074038, 0x1d00e005401a, 0x3d00e807002a, 0x3d00e807001a, 0x2100e806c02a, 0x2100e806c01a, 0x3d0108074036, 0x1d00d805401a, 0x3d00e806c02a, 0x3d00e806c01a, 0x2100e805401a, 0x3d010807402a, 0x3d010807401a, 0x3d00e805401a, 0x9c82e40f204101d00d4052019, 0x9c82e40f204101d00dc052019, 0x9c82e40f203a01b80d4052019, 0x9c82e40f204101d00dc06a019, 0x9c82e40f204101d00dc06a029, 0x9c82e408203a01b80d4052019, 0x4101e808403a, 0x40a13a, 0x41213a, 0x41613a, 0x42213a, 0x42a13a, 0x42e13a, 0x2000f8078034]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq608 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (608+i.val) = code608[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid608 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (608+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq608 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 12] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 60] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 12] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 60] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 12] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 20, 60] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [27, 12, 60] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 12] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 60] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 12] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 20, 60] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [26, 12, 60] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 12] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 20, 60] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [32, 12, 60] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 28 [20, 12, 60] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [26, 32, 20, 12, 60, 92] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 32, 20, 12, 60, 92] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 20, 12, 60, 92] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 12, 60, 92] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 60, 92] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 28 [27, 26, 32, 20, 12, 92] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [28, 32, 60, 64] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 2 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 3 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 4 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 27 0 5 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 31, 25] (by decide)),by decide,by decide⟩

def code640 : List Nat := [0x2000f807802c, 0x2000f807801c, 0x3e010007c03c, 0x1f00f006802c, 0x1f00f006801c, 0x3e00f8078034, 0x1f00f005801c, 0x3e00f807802c, 0x3e00f807801c, 0x2000f006802c, 0x2000f006801c, 0x3e0100078034, 0x2000f005801c, 0x3e010007802c, 0x3e010007801c, 0x1e00d005801c, 0x3e00f006802c, 0x3e00f006801c, 0x3e00f005801c, 0x9d82ec0f603f01e00cc05601b, 0x9d82ec0f603d01e00cc05601b, 0x9d82ec0f603f01e80f005601b, 0x9d82ec0f603f01e80f006601b, 0x9d82ec0f603f01e80f006602b, 0x9d82ec07e03d01e00cc05601b, 0x9d81ec07e03d01e00cc05601b, 0x21010007c03c, 0x3f01f007c03c, 0x4001f008003c, 0x40613c, 0x40e13c, 0x41a13c]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq640 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (640+i.val) = code640[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid640 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (640+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq640 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 31, 21] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 31, 13] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 31, 61] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 25, 21] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 25, 13] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 25, 61] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 21, 13] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 21, 61] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [30, 13, 61] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 21] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 13] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 61] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 13] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 21, 61] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [31, 13, 61] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 13] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 21, 61] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [25, 13, 61] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 29 [21, 13, 61] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 29 [31, 25, 21, 13, 61, 93] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 29 [30, 25, 21, 13, 61, 93] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 29 [30, 31, 21, 13, 61, 93] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 29 [30, 31, 25, 13, 61, 93] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 29 [30, 31, 25, 21, 61, 93] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 29 [30, 31, 25, 21, 13, 93] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 29 [30, 31, 25, 21, 13, 61] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [29, 30, 31, 32] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [29, 30, 61, 62] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [29, 31, 61, 63] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 28 0 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 28 0 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 28 0 2 (by decide)),by decide,by decide⟩

def code672 : List Nat := [0x42213c, 0x42a13c, 0x42e13c, 0x2100f8078036, 0x2100f807802e, 0x2100f807801e, 0x3f010807c03c, 0x1f00f006c02e, 0x1f00f006c01e, 0x3f00f8078036, 0x1f00f005c01e, 0x3f00f807802e, 0x3f00f807801e, 0x2100f806c02e, 0x2100f806c01e, 0x3f010807c036, 0x2100f805c01e, 0x3f010807c02e, 0x3f010807c01e, 0x1f00d805c01e, 0x3f00f806c02e, 0x3f00f806c01e, 0x3f00f805c01e, 0x9e82f40fa04101f00d405a01d, 0x9e82f40fa03e01d80d405a01d, 0x9e82f40fa04101f00ec05a01d, 0x9e82f40fa04101f00ec06a01d, 0x9e82f40fa04101f00ec06a02d, 0x9e82f408203e01d80d405a01d, 0x4101f808403e, 0x40a13e, 0x40e13e]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq672 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (672+i.val) = code672[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid672 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (672+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq672 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 28 0 3 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 28 0 4 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 28 0 5 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 26] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 14] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 62] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 14] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 62] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 14] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 22, 62] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [29, 14, 62] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 14] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 62] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 14] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 22, 62] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [32, 14, 62] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 14] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 22, 62] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [26, 14, 62] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 30 [22, 14, 62] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 30 [32, 26, 22, 14, 62, 94] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 30 [29, 26, 22, 14, 62, 94] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 22, 14, 62, 94] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 26, 14, 62, 94] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 26, 22, 62, 94] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 30 [29, 32, 26, 22, 14, 94] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [30, 32, 62, 64] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 0 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 0 1 (by decide)),by decide,by decide⟩

def code704 : List Nat := [0x41a13e, 0x42213e, 0x42a13e, 0x42e13e, 0x210100078038, 0x210100078030, 0x210100078020, 0x40010808003c, 0x210100070030, 0x210100070020, 0x400108080038, 0x210100060020, 0x400108080030, 0x400108080020, 0x2000f0070030, 0x2000f0070020, 0x400100078038, 0x2000f0060020, 0x400100078030, 0x400100078020, 0x2000e0060020, 0x400100070030, 0x400100070020, 0x400100060020, 0x9f82fc0fe04001d80dc05e01f, 0x9f82fc0fe04102000dc05e01f, 0x9f82fc0fe04102000ec05e01f, 0x9f82fc0fe04102000ec06e01f, 0x9f82fc0fe04102000ec06e02f, 0x9f82fc08204001d80dc05e01f, 0x410200084040, 0x406140]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq704 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (704+i.val) = code704[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid704 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (704+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq704 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 0 2 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 0 3 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 0 4 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 29 0 5 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 15] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 63] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 15] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 63] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 15] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 23, 63] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [32, 15, 63] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 15] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 63] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 15] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 23, 63] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [29, 15, 63] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 15] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 23, 63] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [27, 15, 63] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 31 [23, 15, 63] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [29, 27, 23, 15, 63, 95] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 27, 23, 15, 63, 95] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 23, 15, 63, 95] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 15, 63, 95] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 23, 63, 95] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 31 [32, 29, 27, 23, 15, 95] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [31, 32, 63, 64] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 0 (by decide)),by decide,by decide⟩

def code736 : List Nat := [0x412140, 0x41a140, 0x422140, 0x42a140, 0x42e140, 0x21010007c03a, 0x21010007c032, 0x21010007c022, 0x41010808003e, 0x210100074032, 0x210100074022, 0x41010808003a, 0x210100064022, 0x410108080032, 0x410108080022, 0x2100f8074032, 0x2100f8074022, 0x41010807c03a, 0x2100f8064022, 0x41010807c032, 0x41010807c022, 0x2100e8064022, 0x410108074032, 0x410108074022, 0x410108064022, 0xa0830410204201e80e4062021, 0xa0830410204201f80e4062021, 0xa0830410204201f80f4062021, 0xa0830410204201f80f4072021, 0xa0830410204201f80f4072031, 0xa0830408403f01e80e4062021, 0xa0820408403f01e80e4062021]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq736 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (736+i.val) = code736[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid736 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (736+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq736 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 2 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 3 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 4 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 30 0 5 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 16] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 64] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 16] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 64] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 16] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 24, 64] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [31, 16, 64] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 16] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 64] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 24, 16] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 24, 64] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [30, 16, 64] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 16] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 24, 64] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [28, 16, 64] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 32 [24, 16, 64] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [30, 28, 24, 16, 64, 96] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 28, 24, 16, 64, 96] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 24, 16, 64, 96] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 16, 64, 96] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 64, 96] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 96] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 32 [31, 30, 28, 24, 16, 64] (by decide)),by decide,by decide⟩

def code768 : List Nat := [0x40a142, 0x412142, 0x41a142, 0x422142, 0x42a142, 0x42e142, 0x434218, 0x32015008c044, 0x630138094046, 0x630158094046, 0x630198094046, 0x63012808c006, 0x63015809c046, 0x63019809c046, 0x63013808c006, 0x6301980ac046, 0x63015808c006, 0x63019808c006, 0xa281940aa04d0248118086005, 0x40a146, 0x40e146, 0x416146, 0x41e146, 0x426146, 0x432146, 0x640140094048, 0x640160094048, 0x6401a0094048, 0x640128090008, 0x6401600a0048, 0x6401a00a0048, 0x640140090008]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq768 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (768+i.val) = code768[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid768 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (768+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq768 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 2 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 3 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 4 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 31 0 5 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(conC h (total t) (fun {_ _} b => beforeF b) 5 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 33 [34, 41, 49] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 38, 98] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 42, 98] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 50, 98] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [36, 2, 98] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 42, 98] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 50, 98] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [38, 2, 98] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [42, 50, 98] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [42, 2, 98] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 34 [50, 2, 98] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 34 [33, 36, 38, 42, 50, 2] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 2 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 3 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 4 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 33 0 5 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 39, 99] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 43, 99] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 51, 99] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [36, 3, 99] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 43, 99] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 51, 99] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [39, 3, 99] (by decide)),by decide,by decide⟩

def code800 : List Nat := [0x6401a00b0048, 0x640160090008, 0x6401a0090008, 0xa3819c0ae04f0248120086007, 0x406148, 0x412148, 0x416148, 0x41e148, 0x426148, 0x432148, 0x290128090046, 0x2d0128090046, 0x350128090046, 0x25012008c00a, 0x2e014009c04c, 0x36014009c04c, 0x28013809800c, 0x36017009c04c, 0x2e013809800c, 0x36013809800c, 0x3601700a004c, 0x2e014009800c, 0x36014009800c, 0x36017009800c, 0xa5832c0d605b027813008600b, 0xa5832c0d605b026813008600b, 0xa5832c0d604f026813008600b, 0xa5832c0b604f026813008600b, 0xa5832c0d605b0278134098043, 0x40614c, 0x40e14c, 0x41a14c]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq800 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (800+i.val) = code800[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid800 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (800+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq800 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [43, 51, 99] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [43, 3, 99] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 35 [51, 3, 99] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 35 [36, 33, 39, 43, 51, 3] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 2 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 3 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 4 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 34 0 5 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 40] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 44] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 52] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 36 [35, 34, 4] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 45] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 53] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 5] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 45, 53] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 45, 5] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [38, 53, 5] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [39, 45, 53] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [39, 45, 5] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [39, 53, 5] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 37 [45, 53, 5] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [39, 33, 45, 53, 5, 101] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 33, 45, 53, 5, 101] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 33, 53, 5, 101] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 33, 45, 5, 101] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 37 [38, 39, 33, 45, 53, 101] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 2 (by decide)),by decide,by decide⟩

def code832 : List Nat := [0x41e14c, 0x42614c, 0x43214c, 0x290138098046, 0x2f0138098046, 0x370138098046, 0x27013008c00e, 0x2f014809c046, 0x37014809c046, 0x29013808c00e, 0x37017809c046, 0x2f013808c00e, 0x37013808c00e, 0xa683340da05d028813809600d, 0x40a14e, 0x40e14e, 0x41a14e, 0x41e14e, 0x42614e, 0x43214e, 0x290140098048, 0x3001480a0048, 0x3801480a0048, 0x290140090010, 0x300140098048, 0x380140098048, 0x280130090010, 0x3801800a0048, 0x300140090010, 0x380140090010, 0xa7833c0de05f028814009600f, 0x406150]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq832 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (832+i.val) = code832[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid832 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (832+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq832 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 3 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 4 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 36 0 5 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 34] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 46] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 54] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [37, 34, 6] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 46] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 54] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [40, 34, 6] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 54] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [34, 46, 6] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 38 [34, 54, 6] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 38 [37, 40, 46, 54, 6, 102] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 2 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 3 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 4 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 37 0 5 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 35] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 47] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 55] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [40, 35, 7] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 47] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 55] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [37, 35, 7] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 55] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 47, 7] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 39 [35, 55, 7] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 39 [40, 37, 47, 55, 7, 103] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 0 (by decide)),by decide,by decide⟩

def code864 : List Nat := [0x412150, 0x41a150, 0x41e150, 0x426150, 0x432150, 0x3101480a004e, 0x3901480a004e, 0x29014009c012, 0x3901880a4050, 0x3101480a0012, 0x3901480a0012, 0x3901880a404e, 0x31014809c012, 0x39014809c012, 0x3901880a4012, 0xa883440e20610290134092011, 0xa883440e2061029013c092011, 0xa883440e20520278134092011, 0xa883440c20520278134092011, 0xa883440e2061029013c09a049, 0x4101c80c4052, 0x40a152, 0x412152, 0x41a152, 0x41e152, 0x426152, 0x432152, 0x6a01600ac054, 0x6a01700ac054, 0x6a01d00ac054, 0x6a01580a8014, 0x6a01700b0054]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq864 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (864+i.val) = code864[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid864 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (864+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq864 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 2 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 3 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 4 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 38 0 5 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 48] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 56] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 8] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 56] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 48, 8] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [39, 56, 8] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 56] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 48, 8] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [38, 56, 8] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 40 [48, 56, 8] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [38, 36, 48, 56, 8, 104] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 36, 48, 56, 8, 104] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 56, 8, 104] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 8, 104] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 40 [39, 38, 36, 48, 56, 104] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [40, 48, 56, 64] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 2 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 3 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 4 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 39 0 5 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 105] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 45, 105] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 57, 105] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [42, 9, 105] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [43, 45, 105] (by decide)),by decide,by decide⟩

def code896 : List Nat := [0x6a01d00b0054, 0x6a01600a8014, 0x6a01d00b8054, 0x6a01700a8014, 0x6a01d00a8014, 0xa981cc0b605702a8150086013, 0x406154, 0x40e154, 0x416154, 0x422154, 0x426154, 0x432154, 0x2d01580a8046, 0x2f01580a8046, 0x3b01580a8046, 0x2b015008c016, 0x2d01600a8048, 0x3001600a8048, 0x3c01600a8048, 0x2c0150090018, 0x3d01880b401a, 0xac83640f205a02b8154092019, 0xac83640c205a02b8154092019, 0xac83640f206102d015c0aa049, 0x4101e80c405a, 0x40a15a, 0x41215a, 0x41615a, 0x42215a, 0x42615a, 0x43215a, 0x3001780b8054]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq896 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (896+i.val) = code896[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid896 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (896+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq896 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [43, 57, 105] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [43, 9, 105] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [45, 57, 105] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [45, 9, 105] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 41 [57, 9, 105] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 41 [42, 43, 45, 33, 57, 9] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 2 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 3 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 4 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 40 0 5 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 44, 34] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 46, 34] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 58] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 42 [41, 34, 10] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [44, 41, 35] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 47, 35] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 59] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 43 [41, 35, 11] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 44 [48, 60, 12] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 36, 60, 12, 108] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 12, 108] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 44 [43, 42, 48, 36, 60, 108] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [44, 48, 60, 64] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 2 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 3 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 4 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 43 0 5 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 41] (by decide)),by decide,by decide⟩

def code928 : List Nat := [0x2f01700a804c, 0x3e01780b8054, 0x2f01700a801c, 0x3001700a804c, 0x3e01800b8054, 0x3001700a801c, 0x3e01700a804c, 0x2e015009801c, 0x3e01700a801c, 0xad836c0f605f02e817009601b, 0x40615c, 0x40e15c, 0x41a15c, 0x42215c, 0x42615c, 0x43215c, 0x3101780b804e, 0x3f01880bc05c, 0x3101780b801e, 0x3f01780b804e, 0x2f017009c01e, 0x3f01780b801e, 0x3f01880bc04e, 0x31017809c01e, 0x3f01880bc01e, 0x3f017809c01e, 0xae83740fa06102f015409a01d, 0xae83740fa05e02d815409a01d, 0xae83740fa06102f016c0aa01d, 0xae83740c205e02d815409a01d, 0xae83740fa06102f016c0aa04d, 0x4101f80c405e]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq928 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (928+i.val) = code928[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid928 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (928+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq928 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 37] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 61] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [46, 41, 13] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 37] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 61] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [47, 41, 13] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 61] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 37, 13] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 45 [41, 61, 13] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 45 [46, 47, 37, 61, 13, 109] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 44 0 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 44 0 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 44 0 2 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 44 0 3 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 44 0 4 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 44 0 5 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 38] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 62] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 14] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 62] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 38, 14] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [45, 62, 14] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 62] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 38, 14] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [48, 62, 14] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 46 [38, 62, 14] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [48, 42, 38, 62, 14, 110] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 42, 38, 62, 14, 110] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 62, 14, 110] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 14, 110] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 46 [45, 48, 42, 38, 62, 110] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [46, 48, 62, 64] (by decide)),by decide,by decide⟩

def code960 : List Nat := [0x40a15e, 0x40e15e, 0x41a15e, 0x42215e, 0x42615e, 0x43215e, 0x3101800b8050, 0x4001880c005c, 0x3101800b8020, 0x4001880c0050, 0x3101800a0020, 0x4001880c0020, 0x4001800b8050, 0x3001700a0020, 0x4001800b8020, 0x4001800a0020, 0xaf837c0fe06002d815c09e01f, 0xaf837c0fe061030015c09e01f, 0xaf837c0fe061030016c0ae01f, 0xaf837c0c206002d815c09e01f, 0xaf837c0fe061030016c0ae04f, 0x4102000c4060, 0x406160, 0x412160, 0x41a160, 0x422160, 0x426160, 0x432160, 0x3101800bc05a, 0x3101800bc052, 0x4101880c005e, 0x3101800bc022]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq960 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (960+i.val) = code960[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid960 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (960+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq960 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 2 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 3 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 4 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 45 0 5 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 39] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 63] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 15] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 63] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 39, 15] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [48, 63, 15] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 63] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 39, 15] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [45, 63, 15] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 47 [39, 63, 15] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [45, 43, 39, 63, 15, 111] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 43, 39, 63, 15, 111] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 63, 15, 111] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 15, 111] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 47 [48, 45, 43, 39, 63, 111] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [47, 48, 63, 64] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 2 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 3 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 4 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 46 0 5 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 64] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 16] (by decide)),by decide,by decide⟩

def code992 : List Nat := [0x3101800b4052, 0x4101880c005a, 0x3101800b4022, 0x4101880c0052, 0x3101800a4022, 0x4101880c0022, 0x3101780b4052, 0x4101880bc05a, 0x3101780b4022, 0x4101880bc052, 0x3101780a4022, 0x4101880bc022, 0x4101880b4052, 0x3101680a4022, 0x4101880b4022, 0x4101880a4022, 0xb0838410206202e81640a2021, 0xb0838410206202f81640a2021, 0xb0838410206202f81740a2021, 0xb0838410206202f81740b2021, 0xb083840c405f02e81640a2021, 0xb0838410206202f81740b2051, 0x40a162, 0x412162, 0x41a162, 0x422162, 0x426162, 0x42c214, 0x432162, 0x7201a00cc064, 0x7201b00cc064, 0x7201d00cc064]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq992 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (992+i.val) = code992[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid992 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (992+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq992 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 64] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 16] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 64] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 40, 16] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [47, 64, 16] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 64] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 16] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 64] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 40, 16] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [46, 64, 16] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 64] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 40, 16] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [44, 64, 16] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 48 [40, 64, 16] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [46, 44, 40, 64, 16, 112] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 44, 40, 64, 16, 112] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 40, 64, 16, 112] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 64, 16, 112] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 16, 112] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 48 [47, 46, 44, 40, 64, 112] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 2 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 3 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 4 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(conC h (total t) (fun {_ _} b => beforeF b) 4 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 47 0 5 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 113] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 53, 113] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 57, 113] (by decide)),by decide,by decide⟩

def code1024 : List Nat := [0x7201980c8024, 0x7201b00d0064, 0x7201d00d0064, 0x7201a00c8024, 0x7201d00d8064, 0x7201b00c8024, 0x7201d00c8024, 0xb181cc0d60670328190086023, 0x406164, 0x40e164, 0x416164, 0x41e164, 0x42a164, 0x432164, 0x3501980c8046, 0x3701980c8046, 0x3b01980c8046, 0x33019008c026, 0x3501a00c8048, 0x3801a00c8048, 0x3c01a00c8048, 0x340190090028, 0x3d01c80d402a, 0xb483a40f206a0338194092029, 0xb483a40e206a0338194092029, 0xb483a40f2071035019c0ca049, 0x4101e80e406a, 0x40a16a, 0x41216a, 0x41616a, 0x41e16a, 0x42a16a]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1024 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (1024+i.val) = code1024[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1024 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (1024+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1024 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [50, 17, 113] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 53, 113] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 57, 113] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [51, 17, 113] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 57, 113] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [53, 17, 113] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 49 [57, 17, 113] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 49 [50, 51, 53, 57, 33, 17] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 2 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 3 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 4 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 48 0 5 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 52, 34] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 54, 34] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 58, 34] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 50 [49, 34, 18] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [52, 49, 35] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 55, 35] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 59, 35] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 51 [49, 35, 19] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 52 [56, 60, 20] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 60, 36, 20, 116] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 36, 20, 116] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 52 [51, 50, 56, 60, 36, 116] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [52, 56, 60, 64] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 2 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 3 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 4 (by decide)),by decide,by decide⟩

def code1056 : List Nat := [0x43216a, 0x3801b80d8064, 0x3e01b80d8064, 0x3701b00c804c, 0x3701b00c802c, 0x3e01c00d8064, 0x3801b00c804c, 0x3801b00c802c, 0x3e01b00c804c, 0x3e01b00c802c, 0x36019009802c, 0xb583ac0f606f03681b009602b, 0x40616c, 0x40e16c, 0x41a16c, 0x41e16c, 0x42a16c, 0x43216c, 0x3f01c80dc06c, 0x3901b80d804e, 0x3901b80d802e, 0x3f01b80d804e, 0x3f01b80d802e, 0x3701b009c02e, 0x3f01c80dc04e, 0x3f01c80dc02e, 0x3901b809c02e, 0x3f01b809c02e, 0xb683b40fa071037019409a02d, 0xb683b40fa06e035819409a02d, 0xb683b40e206e035819409a02d, 0xb683b40fa07103701ac0ca02d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1056 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (1056+i.val) = code1056[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1056 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (1056+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1056 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 51 0 5 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 55, 49] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 61] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 37] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [54, 49, 21] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 61] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 37] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [55, 49, 21] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 37] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 61, 21] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 53 [49, 37, 21] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 53 [54, 55, 61, 37, 21, 117] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 52 0 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 52 0 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 52 0 2 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 52 0 3 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 52 0 4 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 52 0 5 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 62] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 38] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 22] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 38] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 62, 22] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [53, 38, 22] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 38] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 62, 22] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [56, 38, 22] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 54 [62, 38, 22] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 54 [56, 50, 62, 38, 22, 118] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 50, 62, 38, 22, 118] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 38, 22, 118] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 22, 118] (by decide)),by decide,by decide⟩

def code1088 : List Nat := [0xb683b40fa07103701ac0ca04d, 0x4101f80e406e, 0x40a16e, 0x40e16e, 0x41a16e, 0x41e16e, 0x42a16e, 0x43216e, 0x4001c80e006c, 0x3901c00d8050, 0x3901c00d8030, 0x4001c80e0050, 0x4001c80e0030, 0x3901c00a0030, 0x4001c00d8050, 0x4001c00d8030, 0x3801b00a0030, 0x4001c00a0030, 0xb783bc0fe070035819c09e02f, 0xb783bc0fe071038019c09e02f, 0xb783bc0e2070035819c09e02f, 0xb783bc0fe07103801ac0ce02f, 0xb783bc0fe07103801ac0ce04f, 0x4102000e4070, 0x406170, 0x412170, 0x41a170, 0x41e170, 0x42a170, 0x432170, 0x3901c00dc06a, 0x4101c80e006e]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1088 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (1088+i.val) = code1088[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1088 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (1088+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1088 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 54 [53, 56, 50, 62, 38, 118] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [54, 56, 62, 64] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 2 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 3 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 4 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 53 0 5 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 63] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 39] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 23] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 39] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 63, 23] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [56, 39, 23] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 39] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 63, 23] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [53, 39, 23] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 55 [63, 39, 23] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [53, 51, 63, 39, 23, 119] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 51, 63, 39, 23, 119] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 39, 23, 119] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 23, 119] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 55 [56, 53, 51, 63, 39, 119] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [55, 56, 63, 64] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 2 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 3 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 4 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 54 0 5 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64] (by decide)),by decide,by decide⟩

def code1120 : List Nat := [0x3901c00dc052, 0x3901c00dc032, 0x4101c80e006a, 0x3901c00d4052, 0x3901c00d4032, 0x4101c80e0052, 0x4101c80e0032, 0x3901c00a4032, 0x4101c80dc06a, 0x3901b80d4052, 0x3901b80d4032, 0x4101c80dc052, 0x4101c80dc032, 0x3901b80a4032, 0x4101c80d4052, 0x4101c80d4032, 0x3901a80a4032, 0x4101c80a4032, 0xb883c410207203681a40a2031, 0xb883c410207203781a40a2031, 0xb883c410207203781b40a2031, 0xb883c40e406f03681a40a2031, 0xb883c410207203781b40d2031, 0xb883c410207203781b40d2051, 0x40a172, 0x412172, 0x41a172, 0x41e172, 0x424210, 0x42a172, 0x432172, 0x3b01d00c8054]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1120 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (1120+i.val) = code1120[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1120 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (1120+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1120 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 40] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 24] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 40] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 24] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 40] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 64, 24] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [55, 40, 24] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 40] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 24] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 40] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 64, 24] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [54, 40, 24] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 40] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 64, 24] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [52, 40, 24] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 56 [64, 40, 24] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [54, 52, 64, 40, 24, 120] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 52, 64, 40, 24, 120] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 64, 40, 24, 120] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 40, 24, 120] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 24, 120] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 56 [55, 54, 52, 64, 40, 120] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 2 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 3 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(conC h (total t) (fun {_ _} b => beforeF b) 3 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 4 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 55 0 5 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [58, 49, 41] (by decide)),by decide,by decide⟩

def code1152 : List Nat := [0x3c01d00c8054, 0x3e01d00c8054, 0x3a01900a8034, 0x3f01e80ec036, 0xba83d40fa07603981940aa035, 0xba83d40f207603981940aa035, 0xba83d40fa07903b01cc0ca055, 0x4101f80f4076, 0x40a176, 0x40e176, 0x416176, 0x422176, 0x42a176, 0x432176, 0x4001e80f0038, 0xbb83dc0fe078039819c0ae037, 0xbb83dc0f2078039819c0ae037, 0xbb83dc0fe07903c01cc0ce057, 0x4102000f4078, 0x406178, 0x412178, 0x416178, 0x422178, 0x42a178, 0x432178, 0x4101e80f0076, 0x3d01e00ec06a, 0x3d01e00ec05a, 0x3d01e00ec03a, 0x4101e80f006a, 0x4101e80f005a, 0x4101e80f003a]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1152 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (1152+i.val) = code1152[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1152 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (1152+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1152 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [59, 49, 41] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [61, 49, 41] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 57 [49, 41, 25] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 58 [60, 62, 26] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 62, 50, 42, 26, 122] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 50, 42, 26, 122] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 58 [57, 60, 62, 50, 42, 122] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [58, 60, 62, 64] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 2 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 3 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 4 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 57 0 5 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 59 [60, 63, 27] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [57, 63, 51, 43, 27, 123] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 51, 43, 27, 123] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 59 [60, 57, 63, 51, 43, 123] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [59, 60, 63, 64] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 1 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 2 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 3 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 4 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 58 0 5 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 44] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 28] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 44] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 28] (by decide)),by decide,by decide⟩

def code1184 : List Nat := [0x3d01e00d405a, 0x3d01e00d403a, 0x3d01e00b403a, 0x4101e80ec06a, 0x4101e80ec05a, 0x4101e80ec03a, 0x3d01d80d405a, 0x3d01d80d403a, 0x3d01d80b403a, 0x4101e80d405a, 0x3d01a80b403a, 0xbc83e410207a03a81a40b2039, 0xbc83e410207a03b81a40b2039, 0xbc83e40f407703a81a40b2039, 0xbc83e410207a03b81d40b2039, 0xbc83e410207a03b81d40d2039, 0xbc83e410207a03b81d40d2059, 0xbc82040f407703a81a40b2039, 0x40a17a, 0x41217a, 0x41617a, 0x41c20c, 0x42217a, 0x42a17a, 0x43217a, 0x4001f80f806c, 0x4001f80f805c, 0x4001f80f803c, 0x3f01f00d805c, 0x3f01f00d803c, 0x3f01f00b803c, 0x4001f00d805c]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1184 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (1184+i.val) = code1184[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1184 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (1184+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1184 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 44] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 52, 28] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [59, 44, 28] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 44] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 28] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 44] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 52, 28] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [58, 44, 28] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [64, 52, 44] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 60 [52, 44, 28] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [58, 64, 52, 44, 28, 124] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 64, 52, 44, 28, 124] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 52, 44, 28, 124] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 44, 28, 124] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 28, 124] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 124] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 60 [59, 58, 64, 52, 44, 28] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 2 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(conC h (total t) (fun {_ _} b => beforeF b) 2 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 3 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 4 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 59 0 5 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 53] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 45] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 29] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 45] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 53, 29] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [62, 45, 29] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 45] (by decide)),by decide,by decide⟩

def code1216 : List Nat := [0x4001f00d803c, 0x4001f00b803c, 0x3e01b00b803c, 0xbd83ec0fe07c03981ac0b603b, 0xbd83ec0fa07c03981ac0b603b, 0xbd83ec0fe07d03e01cc0b603b, 0xbd83ec0fe07d03e01cc0d603b, 0xbd83ec0fe07d03e01cc0d605b, 0x4102000fc07c, 0x40617c, 0x40e17c, 0x41a17c, 0x42217c, 0x42a17c, 0x43217c, 0x4101f80f8076, 0x4101f80f806e, 0x4101f80f805e, 0x4101f80f803e, 0x3f01f00ec06e, 0x3f01f00ec05e, 0x3f01f00ec03e, 0x3f01f00dc05e, 0x3f01f00dc03e, 0x3f01f00bc03e, 0x4101f80ec06e, 0x4101f80ec05e, 0x4101f80dc05e, 0x4101f80dc03e, 0x4101f80bc03e, 0x3f01d80dc05e, 0x3f01d80dc03e]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1216 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (1216+i.val) = code1216[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1216 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (1216+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1216 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 53, 29] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [63, 45, 29] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 61 [53, 45, 29] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 61 [63, 57, 53, 45, 29, 125] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 61 [62, 57, 53, 45, 29, 125] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 45, 29, 125] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 29, 125] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 61 [62, 63, 57, 53, 45, 125] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(cycle h (total t) (fun {_ _} b => beforeF b) [61, 62, 63, 64] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 0 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 0 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 0 2 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 0 3 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 0 4 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 60 0 5 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 46] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 30] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 46] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 30] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 46] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 54, 30] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [61, 46, 30] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 46] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 54, 46] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 54, 30] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [64, 46, 30] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [58, 54, 46] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [58, 54, 30] (by decide)),by decide,by decide⟩

def code1248 : List Nat := [0x3f01d80bc03e, 0x3f01b80bc03e, 0xbe83f410207e03a81b40ba03d, 0xbe83f40fc07b03a81b40ba03d, 0xbe83f410207e03d81b40ba03d, 0xbe83f410207e03d81d40ba03d, 0xbe83f410207e03d81d40da03d, 0xbe83f410207e03d81d40da05d, 0x40a17e, 0x40e17e, 0x414208, 0x41a17e, 0x42217e, 0x42a17e, 0x43217e, 0x4102000f8078, 0x4102000f8070, 0x4102000f8060, 0x4102000f8040, 0x4102000f0070, 0x4102000f0060, 0x4102000f0040, 0x4102000e0060, 0x4102000e0040, 0x4102000c0040, 0x4001f00f0070, 0x4001f00f0060, 0x4001f00f0040, 0x4001f00e0060, 0x4001f00e0040, 0x4001f00c0040, 0x4001e00e0060]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq1248 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (1248+i.val) = code1248[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid1248 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (1248+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq1248 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [58, 46, 30] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 62 [54, 46, 30] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [64, 58, 54, 46, 30, 126] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [61, 58, 54, 46, 30, 126] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 54, 46, 30, 126] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58, 46, 30, 126] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58, 54, 30, 126] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 62 [61, 64, 58, 54, 46, 126] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(conC h (total t) (fun {_ _} b => beforeF b) 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 2 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 3 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 4 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 0 5 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 59] (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 55] (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 47] (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 61, 31] (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 55] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 47] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 59, 31] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 55, 47] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 55, 31] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [64, 47, 31] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 55] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 47] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 59, 31] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 47] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 55, 31] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [61, 47, 31] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 63 [59, 55, 47] (by decide)),by decide,by decide⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem range {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (j : Nat) (hl : 0 ≤ j) (hh : j < 1280) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j)
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  by_cases he0_20 : j < 640
  · by_cases he0_10 : j < 320
    · by_cases he0_5 : j < 160
      · by_cases he0_2 : j < 64
        · by_cases he0_1 : j < 32
          · have v := valid0 h ori sub fit ⟨j-0,by omega⟩
            rw [show 0+(j-0)=j by omega] at v
            exact v
          · have v := valid32 h ori sub fit ⟨j-32,by omega⟩
            rw [show 32+(j-32)=j by omega] at v
            exact v
        · by_cases he2_3 : j < 96
          · have v := valid64 h ori sub fit ⟨j-64,by omega⟩
            rw [show 64+(j-64)=j by omega] at v
            exact v
          · by_cases he3_4 : j < 128
            · have v := valid96 h ori sub fit ⟨j-96,by omega⟩
              rw [show 96+(j-96)=j by omega] at v
              exact v
            · have v := valid128 h ori sub fit ⟨j-128,by omega⟩
              rw [show 128+(j-128)=j by omega] at v
              exact v
      · by_cases he5_7 : j < 224
        · by_cases he5_6 : j < 192
          · have v := valid160 h ori sub fit ⟨j-160,by omega⟩
            rw [show 160+(j-160)=j by omega] at v
            exact v
          · have v := valid192 h ori sub fit ⟨j-192,by omega⟩
            rw [show 192+(j-192)=j by omega] at v
            exact v
        · by_cases he7_8 : j < 256
          · have v := valid224 h ori sub fit ⟨j-224,by omega⟩
            rw [show 224+(j-224)=j by omega] at v
            exact v
          · by_cases he8_9 : j < 288
            · have v := valid256 h ori sub fit ⟨j-256,by omega⟩
              rw [show 256+(j-256)=j by omega] at v
              exact v
            · have v := valid288 h ori sub fit ⟨j-288,by omega⟩
              rw [show 288+(j-288)=j by omega] at v
              exact v
    · by_cases he10_15 : j < 480
      · by_cases he10_12 : j < 384
        · by_cases he10_11 : j < 352
          · have v := valid320 h ori sub fit ⟨j-320,by omega⟩
            rw [show 320+(j-320)=j by omega] at v
            exact v
          · have v := valid352 h ori sub fit ⟨j-352,by omega⟩
            rw [show 352+(j-352)=j by omega] at v
            exact v
        · by_cases he12_13 : j < 416
          · have v := valid384 h ori sub fit ⟨j-384,by omega⟩
            rw [show 384+(j-384)=j by omega] at v
            exact v
          · by_cases he13_14 : j < 448
            · have v := valid416 h ori sub fit ⟨j-416,by omega⟩
              rw [show 416+(j-416)=j by omega] at v
              exact v
            · have v := valid448 h ori sub fit ⟨j-448,by omega⟩
              rw [show 448+(j-448)=j by omega] at v
              exact v
      · by_cases he15_17 : j < 544
        · by_cases he15_16 : j < 512
          · have v := valid480 h ori sub fit ⟨j-480,by omega⟩
            rw [show 480+(j-480)=j by omega] at v
            exact v
          · have v := valid512 h ori sub fit ⟨j-512,by omega⟩
            rw [show 512+(j-512)=j by omega] at v
            exact v
        · by_cases he17_18 : j < 576
          · have v := valid544 h ori sub fit ⟨j-544,by omega⟩
            rw [show 544+(j-544)=j by omega] at v
            exact v
          · by_cases he18_19 : j < 608
            · have v := valid576 h ori sub fit ⟨j-576,by omega⟩
              rw [show 576+(j-576)=j by omega] at v
              exact v
            · have v := valid608 h ori sub fit ⟨j-608,by omega⟩
              rw [show 608+(j-608)=j by omega] at v
              exact v
  · by_cases he20_30 : j < 960
    · by_cases he20_25 : j < 800
      · by_cases he20_22 : j < 704
        · by_cases he20_21 : j < 672
          · have v := valid640 h ori sub fit ⟨j-640,by omega⟩
            rw [show 640+(j-640)=j by omega] at v
            exact v
          · have v := valid672 h ori sub fit ⟨j-672,by omega⟩
            rw [show 672+(j-672)=j by omega] at v
            exact v
        · by_cases he22_23 : j < 736
          · have v := valid704 h ori sub fit ⟨j-704,by omega⟩
            rw [show 704+(j-704)=j by omega] at v
            exact v
          · by_cases he23_24 : j < 768
            · have v := valid736 h ori sub fit ⟨j-736,by omega⟩
              rw [show 736+(j-736)=j by omega] at v
              exact v
            · have v := valid768 h ori sub fit ⟨j-768,by omega⟩
              rw [show 768+(j-768)=j by omega] at v
              exact v
      · by_cases he25_27 : j < 864
        · by_cases he25_26 : j < 832
          · have v := valid800 h ori sub fit ⟨j-800,by omega⟩
            rw [show 800+(j-800)=j by omega] at v
            exact v
          · have v := valid832 h ori sub fit ⟨j-832,by omega⟩
            rw [show 832+(j-832)=j by omega] at v
            exact v
        · by_cases he27_28 : j < 896
          · have v := valid864 h ori sub fit ⟨j-864,by omega⟩
            rw [show 864+(j-864)=j by omega] at v
            exact v
          · by_cases he28_29 : j < 928
            · have v := valid896 h ori sub fit ⟨j-896,by omega⟩
              rw [show 896+(j-896)=j by omega] at v
              exact v
            · have v := valid928 h ori sub fit ⟨j-928,by omega⟩
              rw [show 928+(j-928)=j by omega] at v
              exact v
    · by_cases he30_35 : j < 1120
      · by_cases he30_32 : j < 1024
        · by_cases he30_31 : j < 992
          · have v := valid960 h ori sub fit ⟨j-960,by omega⟩
            rw [show 960+(j-960)=j by omega] at v
            exact v
          · have v := valid992 h ori sub fit ⟨j-992,by omega⟩
            rw [show 992+(j-992)=j by omega] at v
            exact v
        · by_cases he32_33 : j < 1056
          · have v := valid1024 h ori sub fit ⟨j-1024,by omega⟩
            rw [show 1024+(j-1024)=j by omega] at v
            exact v
          · by_cases he33_34 : j < 1088
            · have v := valid1056 h ori sub fit ⟨j-1056,by omega⟩
              rw [show 1056+(j-1056)=j by omega] at v
              exact v
            · have v := valid1088 h ori sub fit ⟨j-1088,by omega⟩
              rw [show 1088+(j-1088)=j by omega] at v
              exact v
      · by_cases he35_37 : j < 1184
        · by_cases he35_36 : j < 1152
          · have v := valid1120 h ori sub fit ⟨j-1120,by omega⟩
            rw [show 1120+(j-1120)=j by omega] at v
            exact v
          · have v := valid1152 h ori sub fit ⟨j-1152,by omega⟩
            rw [show 1152+(j-1152)=j by omega] at v
            exact v
        · by_cases he37_38 : j < 1216
          · have v := valid1184 h ori sub fit ⟨j-1184,by omega⟩
            rw [show 1184+(j-1184)=j by omega] at v
            exact v
          · by_cases he38_39 : j < 1248
            · have v := valid1216 h ori sub fit ⟨j-1216,by omega⟩
              rw [show 1216+(j-1216)=j by omega] at v
              exact v
            · have v := valid1248 h ori sub fit ⟨j-1248,by omega⟩
              rw [show 1248+(j-1248)=j by omega] at v
              exact v
end P40331RootRange

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H1_R1.H1
  intro z zi za z0 z1 zp zo hit seen rk en A dec f hf j hl hh
  obtain ⟨p,t,u,h,ori,full,idz,pc⟩ := p40331ReverseGeometry z zi za z0 z1 zp zo
  have sub : [0,40,48,33] ⊆ u := by
    intro x hx
    apply (full x).mpr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢
    omega
  have fit : Wedge.KFifth.Fits [0,40,48,33] [34] u := by
    refine ⟨34,by decide,(full 34).mpr (by decide),?_⟩
    intro x hx
    exact (full x).mp hx
  have agree : ∀ n, 0<n → f n = Q7.KReach.total t p u n := p40331TotalEq z h full idz pc f hf
  obtain ⟨hm,h0,h1⟩ := P40331RootRange.range h ori sub fit j hl hh
  obtain ⟨k,hk,hv⟩ := hm
  have hk2 : 0 < k/2 := by
    by_contra he
    have t : k=0 ∨ k=1 := by omega
    rcases t with rfl|rfl <;> simp_all
  exact ⟨k,hk,(agree (k/2) hk2).trans hv⟩
