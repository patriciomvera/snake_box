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

def code2560 : List Nat := [0x8103f81bc0be, 0x7f03d81dc0de, 0x7f03d81dc0be, 0x7f03d81bc0be, 0x7f03b81bc0be, 0xfe84041fc0f5076837417a07d, 0xfe83f81f60f5076837417a07d, 0xfe84041fc0fb076837417a07d, 0xfe84041fc0fb07a837417a07d, 0xfe84041fc0fb07a83b417a07d, 0xfe84041fc0fb07a83b41ba07d, 0xfe84041fc0fb07a83b41ba0bd, 0x43a1fe, 0x43e1fe, 0x444220, 0x44a1fe, 0x4521fe, 0x45a1fe, 0x4621fe, 0x8104001f80f8, 0x8104001f80f0, 0x8104001f80e0, 0x8104001f80c0, 0x8104001f00f0, 0x8104001f00e0, 0x8104001f00c0, 0x8104001e00e0, 0x8104001e00c0, 0x8104001c00c0, 0x8003f01f00f0, 0x8003f01f00e0, 0x8003f01f00c0]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2560 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2560+i.val) = code2560[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2560 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2560+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2560 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [128, 110, 94] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 118, 110] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 118, 94] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [122, 110, 94] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 126 [118, 110, 94] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [128, 122, 118, 110, 94, 62] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [125, 122, 118, 110, 94, 62] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 118, 110, 94, 62] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122, 110, 94, 62] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122, 118, 94, 62] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122, 118, 110, 62] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 126 [125, 128, 122, 118, 110, 94] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(conC h (total t) (fun {_ _} b => beforeF b) 7 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 2 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 3 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 4 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 61 1 5 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123] (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119] (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 111] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 95] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 111] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 95] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 119, 111] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 119, 95] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [128, 111, 95] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 111] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 95] (by decide)),by decide,by decide⟩

def code2592 : List Nat := [0x8003f01e00e0, 0x8003f01e00c0, 0x8003f01c00c0, 0x8003e01e00e0, 0x8003e01e00c0, 0x8003e01c00c0, 0x8003c01c00c0, 0xff84001f60f7077837c17e07f, 0xff84042000f7077837c17e07f, 0xff84042000fb077837c17e07f, 0xff84042000fb07b837c17e07f, 0xff84042000fb07b83bc17e07f, 0xff84042000fb07b83bc1be07f, 0xff84042000fb07b83bc1be0bf, 0x436200, 0x43c21c, 0x442200, 0x44a200, 0x452200, 0x45a200, 0x462200, 0x8104001fc0fa, 0x8104001fc0f2, 0x8104001fc0e2, 0x8104001fc0c2, 0x8104001f40f2, 0x8104001f40e2, 0x8104001f40c2, 0x8104001e40e2, 0x8104001e40c2, 0x8104001c40c2, 0x8103f81f40f2]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2592 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2592+i.val) = code2592[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2592 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2592+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2592 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 111] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 119, 95] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [125, 111, 95] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 111] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 119, 95] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [123, 111, 95] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 127 [119, 111, 95] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [125, 123, 119, 111, 95, 63] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 123, 119, 111, 95, 63] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 119, 111, 95, 63] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123, 111, 95, 63] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123, 119, 95, 63] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123, 119, 111, 63] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 127 [128, 125, 123, 119, 111, 95] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(conC h (total t) (fun {_ _} b => beforeF b) 6 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 2 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 3 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 4 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 62 1 5 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124] (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120] (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 112] (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 96] (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120] (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 112] (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 96] (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 112] (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 120, 96] (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [127, 112, 96] (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120] (by decide)),by decide,by decide⟩

def code2624 : List Nat := [0x8103f81f40e2, 0x8103f81f40c2, 0x8103f81e40e2, 0x8103f81e40c2, 0x8103f81c40c2, 0x8103e81e40e2, 0x8103e81e40c2, 0x8103e81c40c2, 0x8103c81c40c2, 0x10084081fa0f90788384182081, 0x10084081fe0f90788384182081, 0x10084081fe0fd0788384182081, 0x10084081fe0fd07c8384182081, 0x10084081fe0fd07c83c4182081, 0x10084081fe0fd07c83c41c2081, 0x43a202, 0x442202, 0x44a202, 0x452202, 0x45a202, 0x462202, 0x277, 0x4f0047, 0x4f00c7, 0x11400a, 0x11800c, 0x11c00e, 0x120010, 0x124012, 0x128014, 0x12c016, 0x130018]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2624 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2624+i.val) = code2624[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2624 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2624+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2624 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 112] (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 96] (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 112] (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 120, 96] (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [126, 112, 96] (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 112] (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 120, 96] (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [124, 112, 96] (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(up h (total t) (fun {_ _} b => beforeF b) 128 [120, 112, 96] (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [126, 124, 120, 112, 96, 64] (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 124, 120, 112, 96, 64] (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 120, 112, 96, 64] (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 112, 96, 64] (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 96, 64] (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(low h (total t) (fun {_ _} b => beforeF b) 128 [127, 126, 124, 120, 112, 64] (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 2 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 3 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 4 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(bitC h (total t) (fun {_ _} b => beforeF b) 63 1 5 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.KFifth.pick fit (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(dblC h 34 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(dblC h 34 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.KFifth.gone h fit 3 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.KFifth.gone h fit 4 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.KFifth.gone h fit 5 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.KFifth.gone h fit 6 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.KFifth.gone h fit 7 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.KFifth.gone h fit 8 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.KFifth.gone h fit 9 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.KFifth.gone h fit 10 (by decide)),by decide,by decide⟩

def code2656 : List Nat := [0x13401a, 0x13801c, 0x13c01e, 0x140020, 0x144022, 0x148024, 0x14c026, 0x150028, 0x15402a, 0x15802c, 0x15c02e, 0x160030, 0x164032, 0x168034, 0x16c036, 0x170038, 0x17403a, 0x17803c, 0x17c03e, 0x180040, 0x184042, 0x19404a, 0x19804c, 0x19c04e, 0x1a0050, 0x1a4052, 0x1ac056, 0x1b0058, 0x1b405a, 0x1b805c, 0x1bc05e, 0x1c0060]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2656 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2656+i.val) = code2656[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2656 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2656+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2656 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.KFifth.gone h fit 11 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.KFifth.gone h fit 12 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.KFifth.gone h fit 13 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.KFifth.gone h fit 14 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.KFifth.gone h fit 15 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.KFifth.gone h fit 16 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.KFifth.gone h fit 17 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.KFifth.gone h fit 18 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.KFifth.gone h fit 19 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.KFifth.gone h fit 20 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.KFifth.gone h fit 21 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.KFifth.gone h fit 22 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.KFifth.gone h fit 23 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.KFifth.gone h fit 24 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.KFifth.gone h fit 25 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.KFifth.gone h fit 26 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(Wedge.KFifth.gone h fit 27 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(Wedge.KFifth.gone h fit 28 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(Wedge.KFifth.gone h fit 29 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(Wedge.KFifth.gone h fit 30 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(Wedge.KFifth.gone h fit 31 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(Wedge.KFifth.gone h fit 35 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(Wedge.KFifth.gone h fit 36 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(Wedge.KFifth.gone h fit 37 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(Wedge.KFifth.gone h fit 38 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(Wedge.KFifth.gone h fit 39 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(Wedge.KFifth.gone h fit 41 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(Wedge.KFifth.gone h fit 42 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(Wedge.KFifth.gone h fit 43 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(Wedge.KFifth.gone h fit 44 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(Wedge.KFifth.gone h fit 45 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(Wedge.KFifth.gone h fit 46 (by decide)),by decide,by decide⟩

def code2688 : List Nat := [0x1c4062, 0x1cc066, 0x1d0068, 0x1d406a, 0x1d806c, 0x1dc06e, 0x1e0070, 0x1e4072, 0x1e8074, 0x1ec076, 0x1f0078, 0x1f407a, 0x1f807c, 0x1fc07e, 0x200080, 0x204082, 0x990488064028011, 0x9904a0244032011, 0x9d0488074028011, 0x9d04a024403a011, 0x9f048807c028011, 0x9f04a024403e011, 0x520244028011, 0x4a0244048011, 0xa904880a4028011, 0xa904a0244052011, 0xad04880b4028011, 0xad04a024405a011, 0xaf04880bc028011, 0xaf04a024405e011, 0xb504880d4028011, 0xb504a024406a011]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2688 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2688+i.val) = code2688[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2688 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2688+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2688 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(Wedge.KFifth.gone h fit 47 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(Wedge.KFifth.gone h fit 49 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(Wedge.KFifth.gone h fit 50 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(Wedge.KFifth.gone h fit 51 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(Wedge.KFifth.gone h fit 52 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(Wedge.KFifth.gone h fit 53 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(Wedge.KFifth.gone h fit 54 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(Wedge.KFifth.gone h fit 55 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(Wedge.KFifth.gone h fit 56 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(Wedge.KFifth.gone h fit 57 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(Wedge.KFifth.gone h fit 58 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(Wedge.KFifth.gone h fit 59 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(Wedge.KFifth.gone h fit 60 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(Wedge.KFifth.gone h fit 61 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(Wedge.KFifth.gone h fit 62 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(Wedge.KFifth.gone h fit 63 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 7 0 8 0 11 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 7 0 8 1 11 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 7 0 8 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 7 0 8 1 13 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 7 0 8 0 14 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 7 0 8 1 14 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 7 0 8 0 16 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 7 0 8 1 16 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 7 0 8 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 7 0 8 1 19 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 7 0 8 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 7 0 8 1 21 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 7 0 8 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 7 0 8 1 22 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 7 0 8 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 7 0 8 1 25 0 (by decide)),by decide,by decide⟩

def code2720 : List Nat := [0xb704880dc028011, 0xb704a024406e011, 0xbb04880ec028011, 0xbb04a0244076011, 0xc10488104028011, 0xc104a0244082011, 0xc90488124028011, 0xc904a0244092011, 0xcd0488134028011, 0xcd04a024409a011, 0xcf048813c028011, 0xcf04a024409e011, 0xe10488184028011, 0xe104a02440c2011, 0xf104881c4028011, 0xf104a02440e2011, 0x7a0244028011, 0x4a02440e8011, 0xf904881e4028011, 0xf904a02440f2011, 0xfd04881f4028011, 0xfd04a02440fa011, 0xff04881fc028011, 0xff04a02440fe011, 0x990488090032011, 0xa404c8244032011, 0x15e09904880bc032011, 0x1920990488124032011, 0x19a0990488134032011, 0x19e099048813c032011, 0x9904881d0032011, 0xf404c8244032011]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2720 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2720+i.val) = code2720[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2720 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2720+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2720 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 7 0 8 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 7 0 8 1 26 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 7 0 8 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 7 0 8 1 28 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 7 0 8 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 7 0 8 1 31 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 7 0 8 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 7 0 8 1 35 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 7 0 8 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 7 0 8 1 37 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 7 0 8 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 7 0 8 1 38 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 7 0 8 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 7 0 8 1 47 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 7 0 8 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 7 0 8 1 55 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 7 0 8 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 7 0 8 1 56 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 7 0 8 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 7 0 8 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 7 0 8 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 7 0 8 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 7 0 8 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 7 0 8 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 7 0 11 0 16 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 7 0 11 0 16 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 7 0 11 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 7 0 11 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 7 0 11 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 7 0 11 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 7 0 11 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 7 0 11 0 56 1 (by decide)),by decide,by decide⟩

def code2752 : List Nat := [0x9d048809003a011, 0xa404e824403a011, 0x18209d048810403a011, 0x19209d048812403a011, 0x19a09d048813403a011, 0x19e09d048813c03a011, 0x9d04881d003a011, 0xf404e824403a011, 0x9f048809003e011, 0xa404f824403e011, 0x15209f04880a403e011, 0x17609f04880ec03e011, 0x19209f048812403e011, 0x19a09f048813403e011, 0x19e09f048813c03e011, 0x9f04881d003e011, 0xf404f824403e011, 0xa904880a4048011, 0xa90520244052011, 0xad04880b4048011, 0xad052024405a011, 0xaf04880bc048011, 0xaf052024405e011, 0xb504880d4048011, 0xb5052024406a011, 0xb704880dc048011, 0xb7052024406e011, 0xbb04880ec048011, 0xbb0520244076011, 0xc10488104048011, 0xc10520244082011, 0xc90488124048011]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2752 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2752+i.val) = code2752[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2752 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2752+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2752 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 7 0 13 0 16 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 7 0 13 0 16 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 7 0 13 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 7 0 13 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 7 0 13 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 7 0 13 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 7 0 13 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 7 0 13 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 7 0 14 0 16 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 7 0 14 0 16 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 7 0 14 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 7 0 14 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 7 0 14 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 7 0 14 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 7 0 14 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 7 0 14 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 7 0 14 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 7 0 16 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 7 0 16 1 19 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 7 0 16 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 7 0 16 1 21 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 7 0 16 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 7 0 16 1 22 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 7 0 16 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 7 0 16 1 25 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 7 0 16 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 7 0 16 1 26 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 7 0 16 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 7 0 16 1 28 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 7 0 16 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 7 0 16 1 31 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 7 0 16 0 35 0 (by decide)),by decide,by decide⟩

def code2784 : List Nat := [0xc90520244092011, 0xcd0488134048011, 0xcd052024409a011, 0xcf048813c048011, 0xcf052024409e011, 0xe10488184048011, 0xe105202440c2011, 0xf104881c4048011, 0xf105202440e2011, 0x7a0244048011, 0x5202440e8011, 0xf904881e4048011, 0xf905202440f2011, 0xfd04881f4048011, 0xfd05202440fa011, 0xff04881fc048011, 0xff05202440fe011, 0x1920a90488124052011, 0x19a0a90488134052011, 0x19e0a9048813c052011, 0xa904881d0052011, 0xf40548244052011, 0x1920ad048812405a011, 0x19a0ad048813405a011, 0x19e0ad048813c05a011, 0xad04881d005a011, 0xf4056824405a011, 0x16a0af04880d405e011, 0x16e0af04880dc05e011, 0x1920af048812405e011, 0x19a0af048813405e011, 0x19e0af048813c05e011]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2784 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2784+i.val) = code2784[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2784 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2784+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2784 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 7 0 16 1 35 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 7 0 16 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 7 0 16 1 37 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 7 0 16 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 7 0 16 1 38 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 7 0 16 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 7 0 16 1 47 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 7 0 16 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 7 0 16 1 55 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 7 0 16 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 7 0 16 1 56 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 7 0 16 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 7 0 16 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 7 0 16 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 7 0 16 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 7 0 16 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 7 0 16 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 7 0 19 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 7 0 19 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 7 0 19 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 7 0 19 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 7 0 19 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 7 0 21 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 7 0 21 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 7 0 21 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 7 0 21 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 7 0 21 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 7 0 22 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 7 0 22 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 7 0 22 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 7 0 22 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 7 0 22 0 38 0 (by decide)),by decide,by decide⟩

def code2816 : List Nat := [0xaf04881d005e011, 0xf4057824405e011, 0x1820b5048810406a011, 0x1920b5048812406a011, 0x19a0b5048813406a011, 0x19e0b5048813c06a011, 0xb504881d006a011, 0xf405a824406a011, 0x1fe0b504881fc06a011, 0x1920b7048812406e011, 0x19a0b7048813406e011, 0x19e0b7048813c06e011, 0xb704881d006e011, 0xf405b824406e011, 0x1920bb0488124076011, 0x19a0bb0488134076011, 0x19e0bb048813c076011, 0xbb04881d0076011, 0xf405d8244076011, 0x1920c10488124082011, 0x19a0c10488134082011, 0x19e0c1048813c082011, 0xc104881d0082011, 0xf40608244082011, 0x1fa0c104881f4082011, 0x1fe0c104881fc082011, 0x19a0c90488134092011, 0x19e0c9048813c092011, 0x1c20c90488184092011, 0x1e20c904881c4092011, 0xc904881d0092011, 0xf40648244092011]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2816 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2816+i.val) = code2816[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2816 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2816+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2816 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 7 0 22 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 7 0 22 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 7 0 25 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 7 0 25 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 7 0 25 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 7 0 25 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 7 0 25 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 7 0 25 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 7 0 25 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 7 0 26 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 7 0 26 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 7 0 26 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 7 0 26 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 7 0 26 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 7 0 28 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 7 0 28 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 7 0 28 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 7 0 28 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 7 0 28 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 7 0 31 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 7 0 31 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 7 0 31 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 7 0 31 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 7 0 31 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 7 0 31 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 7 0 31 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 7 0 35 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 7 0 35 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 7 0 35 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 7 0 35 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 7 0 35 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 7 0 35 0 56 1 (by decide)),by decide,by decide⟩

def code2848 : List Nat := [0x1f20c904881e4092011, 0x1fa0c904881f4092011, 0x1fe0c904881fc092011, 0x19e0cd048813c09a011, 0x1c20cd048818409a011, 0x1e20cd04881c409a011, 0xcd04881d009a011, 0xf4066824409a011, 0x1f20cd04881e409a011, 0x1fa0cd04881f409a011, 0x1fe0cd04881fc09a011, 0x1c20cf048818409e011, 0x1e20cf04881c409e011, 0xcf04881d009e011, 0xf4067824409e011, 0x1f20cf04881e409e011, 0x1fa0cf04881f409e011, 0x1fe0cf04881fc09e011, 0xe104881d00c2011, 0xf407082440c2011, 0x1fe0e104881fc0c2011, 0xf104881d00e2011, 0xf407882440e2011, 0xf904881e40e8011, 0xf907a02440f2011, 0xfd04881f40e8011, 0xfd07a02440fa011, 0xff04881fc0e8011, 0xff07a02440fe011, 0x1fe0fd04881fc0fa011, 0x9d04c8074032014, 0x9d04c825003a019]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2848 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2848+i.val) = code2848[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2848 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2848+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2848 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 7 0 35 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 7 0 35 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 7 0 35 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 7 0 37 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 7 0 37 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 7 0 37 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 7 0 37 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 7 0 37 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 7 0 37 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 7 0 37 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 7 0 37 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 7 0 38 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 7 0 38 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 7 0 38 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 7 0 38 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 7 0 38 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 7 0 38 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 7 0 38 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 7 0 47 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 7 0 47 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 7 0 47 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 7 0 55 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 7 0 55 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 7 0 56 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 7 0 56 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 7 0 56 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 7 0 56 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 7 0 56 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 7 0 56 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 7 0 61 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 8 0 11 0 13 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 8 1 11 0 13 0 (by decide)),by decide,by decide⟩

def code2880 : List Nat := [0x9f04c807c032014, 0x9f04c825003e019, 0x520264032014, 0xa904c8250052019, 0xad04c80b4032014, 0xad04c825005a019, 0xaf04c80bc032014, 0xaf04c825005e019, 0xb704c80dc032014, 0xb704c825006e019, 0xbb04c80ec032014, 0xbb04c8250076019, 0xc104c8104032014, 0xc104c8250082019, 0xc904c8124032014, 0xc904c8250092019, 0xcd04c8134032014, 0xcd04c825009a019, 0xcf04c813c032014, 0xcf04c825009e019, 0xe104c8184032014, 0xe104c82500c2019, 0xf104c81c4032014, 0xf104c82500e2019, 0x7a0264032014, 0x4c82500e8019, 0xf904c82500f2019, 0xfd04c81f4032014, 0xfd04c82500fa019, 0xff04c81fc032014, 0xff04c82500fe019, 0x9f04e807c03a014]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2880 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2880+i.val) = code2880[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2880 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2880+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2880 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 8 0 11 0 14 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 8 1 11 0 14 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 8 0 11 0 16 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 8 1 11 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 8 0 11 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 8 1 11 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 8 0 11 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 8 1 11 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 8 0 11 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 8 1 11 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 8 0 11 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 8 1 11 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 8 0 11 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 8 1 11 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 8 0 11 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 8 1 11 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 8 0 11 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 8 1 11 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 8 0 11 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 8 1 11 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 8 0 11 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 8 1 11 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 8 0 11 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 8 1 11 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 8 0 11 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 8 1 11 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 8 1 11 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 8 0 11 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 8 1 11 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 8 0 11 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 8 1 11 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 8 0 13 0 14 0 (by decide)),by decide,by decide⟩

def code2912 : List Nat := [0x9f04e825003e01d, 0x52027403a014, 0xa904e80a403a014, 0xa904e825005201d, 0xad04e80b403a014, 0xad04e825005a01d, 0xaf04e80bc03a014, 0xaf04e825005e01d, 0xb504e80d403a014, 0xb504e825006a01d, 0xb704e80dc03a014, 0xb704e825006e01d, 0xbb04e80ec03a014, 0xbb04e825007601d, 0xc104e810403a014, 0xc104e825008201d, 0xc904e812403a014, 0xc904e825009201d, 0xcd04e813403a014, 0xcd04e825009a01d, 0xcf04e813c03a014, 0xcf04e825009e01d, 0xe104e818403a014, 0xe104e82500c201d, 0xf104e81c403a014, 0xf104e82500e201d, 0x7a027403a014, 0x4e82500e801d, 0xf904e81e403a014, 0xf904e82500f201d, 0xfd04e81f403a014, 0xfd04e82500fa01d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2912 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2912+i.val) = code2912[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2912 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2912+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2912 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 8 1 13 0 14 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 8 0 13 0 16 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 8 0 13 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 8 1 13 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 8 0 13 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 8 1 13 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 8 0 13 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 8 1 13 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 8 0 13 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 8 1 13 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 8 0 13 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 8 1 13 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 8 0 13 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 8 1 13 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 8 0 13 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 8 1 13 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 8 0 13 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 8 1 13 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 8 0 13 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 8 1 13 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 8 0 13 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 8 1 13 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 8 0 13 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 8 1 13 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 8 0 13 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 8 1 13 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 8 0 13 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 8 1 13 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 8 0 13 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 8 1 13 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 8 0 13 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 8 1 13 0 61 0 (by decide)),by decide,by decide⟩

def code2944 : List Nat := [0xff04e81fc03a014, 0xff04e82500fe01d, 0x52027c03e014, 0x4f825004801f, 0xa904f80a403e014, 0xa904f825005201f, 0xad04f80b403e014, 0xad04f825005a01f, 0xaf04f80bc03e014, 0xaf04f825005e01f, 0xb504f80d403e014, 0xb504f825006a01f, 0xb704f80dc03e014, 0xb704f825006e01f, 0xbb04f80ec03e014, 0xbb04f825007601f, 0xc104f810403e014, 0xc104f825008201f, 0xc904f812403e014, 0xc904f825009201f, 0xcd04f813403e014, 0xcd04f825009a01f, 0xcf04f813c03e014, 0xcf04f825009e01f, 0xe104f818403e014, 0xe104f82500c201f, 0xf104f81c403e014, 0xf104f82500e201f, 0x7a027c03e014, 0x4f82500e801f, 0xf904f81e403e014, 0xf904f82500f201f]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2944 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2944+i.val) = code2944[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2944 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2944+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2944 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 8 0 13 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 8 1 13 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 8 0 14 0 16 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 8 1 14 0 16 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 8 0 14 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 8 1 14 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 8 0 14 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 8 1 14 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 8 0 14 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 8 1 14 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 8 0 14 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 8 1 14 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 8 0 14 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 8 1 14 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 8 0 14 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 8 1 14 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 8 0 14 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 8 1 14 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 8 0 14 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 8 1 14 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 8 0 14 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 8 1 14 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 8 0 14 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 8 1 14 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 8 0 14 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 8 1 14 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 8 0 14 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 8 1 14 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 8 0 14 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 8 1 14 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 8 0 14 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 8 1 14 0 59 0 (by decide)),by decide,by decide⟩

def code2976 : List Nat := [0xfd04f81f403e014, 0xfd04f82500fa01f, 0xff04f81fc03e014, 0xff04f82500fe01f, 0x548290052014, 0x56829005a014, 0x57829005e014, 0x5a829006a014, 0x5b829006e014, 0x5d8290076014, 0x608290082014, 0x608250082024, 0x648290092014, 0x648250092024, 0x66829009a014, 0x66825009a024, 0x67829009e014, 0x67825009e024, 0x7082900c2014, 0x7082500c2024, 0x7882900e2014, 0x7c82900f2014, 0x7e82900fa014, 0x7f82900fe014, 0x7f82500fe024, 0xad05480b4052014, 0xad054825005a029, 0xaf05480bc052014, 0xaf054825005e029, 0xb505480d4052014, 0xbb05480ec052014, 0xbb0548250076029]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq2976 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2976+i.val) = code2976[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid2976 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (2976+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq2976 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 8 0 14 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 8 1 14 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 8 0 14 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 8 1 14 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 8 0 16 1 19 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 8 0 16 1 21 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 8 0 16 1 22 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 8 0 16 1 25 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 8 0 16 1 26 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 8 0 16 1 28 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 8 0 16 1 31 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 8 1 16 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 8 0 16 1 35 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 8 1 16 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 8 0 16 1 37 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 8 1 16 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 8 0 16 1 38 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 8 1 16 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 8 0 16 1 47 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 8 1 16 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 8 0 16 1 55 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 8 0 16 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 8 0 16 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 8 0 16 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 8 1 16 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 8 0 19 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 8 1 19 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 8 0 19 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 8 1 19 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 8 0 19 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 8 0 19 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 8 1 19 0 28 0 (by decide)),by decide,by decide⟩

def code3008 : List Nat := [0xc10548104052014, 0xc10548250082029, 0xc90548124052014, 0xc90548250092029, 0xcd0548134052014, 0xcd054825009a029, 0xcf054813c052014, 0xcf054825009e029, 0xe10548184052014, 0xe105482500c2029, 0xf105481c4052014, 0xf105482500e2029, 0x7a02a4052014, 0x5482500e8029, 0xfd05481f4052014, 0xfd05482500fa029, 0xff05481fc052014, 0xff05482500fe029, 0xaf05680bc05a014, 0xaf056825005e02d, 0xb505680d405a014, 0xb5056825006a02d, 0xb705680dc05a014, 0xb7056825006e02d, 0xbb05680ec05a014, 0xbb056825007602d, 0xc1056810405a014, 0xc1056825008202d, 0xc9056812405a014, 0xc9056825009202d, 0xcd056813405a014, 0xcd056825009a02d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3008 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3008+i.val) = code3008[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3008 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3008+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3008 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 8 0 19 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 8 1 19 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 8 0 19 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 8 1 19 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 8 0 19 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 8 1 19 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 8 0 19 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 8 1 19 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 8 0 19 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 8 1 19 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 8 0 19 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 8 1 19 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 8 0 19 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 8 1 19 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 8 0 19 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 8 1 19 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 8 0 19 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 8 1 19 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 8 0 21 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 8 1 21 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 8 0 21 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 8 1 21 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 8 0 21 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 8 1 21 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 8 0 21 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 8 1 21 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 8 0 21 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 8 1 21 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 8 0 21 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 8 1 21 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 8 0 21 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 8 1 21 0 37 0 (by decide)),by decide,by decide⟩

def code3040 : List Nat := [0xcf056813c05a014, 0xcf056825009e02d, 0xe1056818405a014, 0xe105682500c202d, 0xf105681c405a014, 0xf105682500e202d, 0x7a02b405a014, 0x5682500e802d, 0xf905681e405a014, 0xf905682500f202d, 0xfd05681f405a014, 0xfd05682500fa02d, 0xff05681fc05a014, 0xff05682500fe02d, 0xb505780d405e014, 0xb5057825006a02f, 0xb705780dc05e014, 0xb7057825006e02f, 0xbb05780ec05e014, 0xbb057825007602f, 0xc1057810405e014, 0xc1057825008202f, 0xc9057812405e014, 0xc9057825009202f, 0xcd057813405e014, 0xcd057825009a02f, 0xcf057813c05e014, 0xcf057825009e02f, 0xe1057818405e014, 0xe105782500c202f, 0xf105781c405e014, 0xf105782500e202f]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3040 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3040+i.val) = code3040[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3040 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3040+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3040 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 8 0 21 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 8 1 21 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 8 0 21 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 8 1 21 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 8 0 21 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 8 1 21 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 8 0 21 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 8 1 21 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 8 0 21 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 8 1 21 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 8 0 21 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 8 1 21 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 8 0 21 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 8 1 21 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 8 0 22 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 8 1 22 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 8 0 22 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 8 1 22 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 8 0 22 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 8 1 22 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 8 0 22 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 8 1 22 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 8 0 22 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 8 1 22 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 8 0 22 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 8 1 22 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 8 0 22 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 8 1 22 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 8 0 22 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 8 1 22 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 8 0 22 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 8 1 22 0 55 0 (by decide)),by decide,by decide⟩

def code3072 : List Nat := [0x7a02bc05e014, 0x5782500e802f, 0xf905781e405e014, 0xf905782500f202f, 0xfd05781f405e014, 0xfd05782500fa02f, 0xff05781fc05e014, 0xff05782500fe02f, 0xbb05a80ec06a014, 0xbb05a8250076035, 0xc105a810406a014, 0xc105a8250082035, 0xc905a812406a014, 0xc905a8250092035, 0xcd05a813406a014, 0xcd05a825009a035, 0xcf05a813c06a014, 0xcf05a825009e035, 0xe105a818406a014, 0xe105a82500c2035, 0xf105a81c406a014, 0xf105a82500e2035, 0x7a02d406a014, 0x5a82500e8035, 0xf905a81e406a014, 0xfd05a81f406a014, 0xfd05a82500fa035, 0xff05a81fc06a014, 0xff05a82500fe035, 0xbb05b80ec06e014, 0xbb05b8250076037, 0xc105b810406e014]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3072 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3072+i.val) = code3072[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3072 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3072+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3072 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 8 0 22 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 8 1 22 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 8 0 22 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 8 1 22 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 8 0 22 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 8 1 22 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 8 0 22 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 8 1 22 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 8 0 25 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 8 1 25 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 8 0 25 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 8 1 25 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 8 0 25 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 8 1 25 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 8 0 25 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 8 1 25 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 8 0 25 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 8 1 25 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 8 0 25 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 8 1 25 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 8 0 25 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 8 1 25 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 8 0 25 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 8 1 25 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 8 0 25 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 8 0 25 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 8 1 25 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 8 0 25 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 8 1 25 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 8 0 26 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 8 1 26 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 8 0 26 0 31 0 (by decide)),by decide,by decide⟩

def code3104 : List Nat := [0xc105b8250082037, 0xc905b812406e014, 0xc905b8250092037, 0xcd05b813406e014, 0xcd05b825009a037, 0xcf05b813c06e014, 0xcf05b825009e037, 0xe105b818406e014, 0xe105b82500c2037, 0xf105b81c406e014, 0xf105b82500e2037, 0x7a02dc06e014, 0x5b82500e8037, 0xf905b82500f2037, 0xfd05b81f406e014, 0xfd05b82500fa037, 0xff05b81fc06e014, 0xff05b82500fe037, 0xc105d8104076014, 0xc105d825008203b, 0xc905d8124076014, 0xc905d825009203b, 0xcd05d8134076014, 0xcd05d825009a03b, 0xcf05d813c076014, 0xcf05d825009e03b, 0xe105d8184076014, 0xe105d82500c203b, 0xf105d81c4076014, 0xf105d82500e203b, 0x7a02ec076014, 0x5d82500e803b]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3104 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3104+i.val) = code3104[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3104 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3104+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3104 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 8 1 26 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 8 0 26 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 8 1 26 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 8 0 26 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 8 1 26 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 8 0 26 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 8 1 26 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 8 0 26 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 8 1 26 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 8 0 26 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 8 1 26 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 8 0 26 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 8 1 26 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 8 1 26 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 8 0 26 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 8 1 26 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 8 0 26 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 8 1 26 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 8 0 28 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 8 1 28 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 8 0 28 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 8 1 28 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 8 0 28 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 8 1 28 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 8 0 28 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 8 1 28 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 8 0 28 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 8 1 28 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 8 0 28 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 8 1 28 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 8 0 28 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 8 1 28 0 56 0 (by decide)),by decide,by decide⟩

def code3136 : List Nat := [0xf905d81e4076014, 0xf905d82500f203b, 0xfd05d81f4076014, 0xfd05d82500fa03b, 0xff05d81fc076014, 0xff05d82500fe03b, 0xc90608124082014, 0xc90608250092041, 0xcd0608134082014, 0xcd060825009a041, 0xcf060813c082014, 0xcf060825009e041, 0xe10608184082014, 0xe106082500c2041, 0xf106081c4082014, 0xf106082500e2041, 0x7a0304082014, 0x6082500e8041, 0xf906081e4082014, 0xf906082500f2041, 0xfd06081f4082014, 0xfd06082500fa041, 0xff06081fc082014, 0xff06082500fe041, 0xcd0648134092014, 0xcd064825009a049, 0xcf064813c092014, 0xcf064825009e049, 0xe10648184092014, 0xe106482500c2049, 0xf106481c4092014, 0xf106482500e2049]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3136 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3136+i.val) = code3136[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3136 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3136+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3136 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 8 0 28 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 8 1 28 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 8 0 28 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 8 1 28 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 8 0 28 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 8 1 28 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 8 0 31 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 8 1 31 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 8 0 31 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 8 1 31 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 8 0 31 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 8 1 31 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 8 0 31 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 8 1 31 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 8 0 31 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 8 1 31 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 8 0 31 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 8 1 31 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 8 0 31 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 8 1 31 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 8 0 31 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 8 1 31 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 8 0 31 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 8 1 31 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 8 0 35 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 8 1 35 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 8 0 35 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 8 1 35 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 8 0 35 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 8 1 35 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 8 0 35 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 8 1 35 0 55 0 (by decide)),by decide,by decide⟩

def code3168 : List Nat := [0x7a0324092014, 0x6482500e8049, 0xf906481e4092014, 0xf906482500f2049, 0xfd06481f4092014, 0xfd06482500fa049, 0xff06481fc092014, 0xff06482500fe049, 0xcf066813c09a014, 0xcf066825009e04d, 0xe1066818409a014, 0xe106682500c204d, 0xf106681c409a014, 0xf106682500e204d, 0x7a033409a014, 0x6682500e804d, 0xf906681e409a014, 0xf906682500f204d, 0xfd06681f409a014, 0xfd06682500fa04d, 0xff06681fc09a014, 0xff06682500fe04d, 0xe1067818409e014, 0xe106782500c204f, 0xf106781c409e014, 0xf106782500e204f, 0x7a033c09e014, 0x6782500e804f, 0xf906781e409e014, 0xf906782500f204f, 0xfd06781f409e014, 0xfd06782500fa04f]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3168 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3168+i.val) = code3168[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3168 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3168+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3168 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 8 0 35 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 8 1 35 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 8 0 35 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 8 1 35 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 8 0 35 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 8 1 35 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 8 0 35 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 8 1 35 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 8 0 37 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 8 1 37 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 8 0 37 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 8 1 37 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 8 0 37 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 8 1 37 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 8 0 37 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 8 1 37 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 8 0 37 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 8 1 37 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 8 0 37 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 8 1 37 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 8 0 37 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 8 1 37 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 8 0 38 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 8 1 38 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 8 0 38 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 8 1 38 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 8 0 38 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 8 1 38 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 8 0 38 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 8 1 38 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 8 0 38 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 8 1 38 0 61 0 (by decide)),by decide,by decide⟩

def code3200 : List Nat := [0xff06781fc09e014, 0xff06782500fe04f, 0xf107081c40c2014, 0xf107082500e2061, 0x7a03840c2014, 0x7082500e8061, 0xf907081e40c2014, 0xf907082500f2061, 0xfd07081f40c2014, 0xfd07082500fa061, 0xff07081fc0c2014, 0xff07082500fe061, 0x7a03c40e2014, 0x7882500e8071, 0xf907881e40e2014, 0xf907882500f2071, 0xfd07881f40e2014, 0xfd07882500fa071, 0xff07881fc0e2014, 0xff07882500fe071, 0x7c83d00f2014, 0x7c82500f2074, 0x7e83d00fa014, 0x7e82500fa074, 0x7f83d00fe014, 0x7f82500fe074, 0xfd07c81f40f2014, 0xfd07c82500fa079, 0xff07c81fc0f2014, 0xff07c82500fe079, 0xff07e81fc0fa014, 0xff07e82500fe07d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3200 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3200+i.val) = code3200[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3200 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3200+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3200 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 8 0 38 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 8 1 38 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 8 0 47 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 8 1 47 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 8 0 47 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 8 1 47 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 8 0 47 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 8 1 47 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 8 0 47 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 8 1 47 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 8 0 47 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 8 1 47 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 8 0 55 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 8 1 55 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 8 0 55 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 8 1 55 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 8 0 55 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 8 1 55 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 8 0 55 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 8 1 55 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 8 0 56 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 8 1 56 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 8 0 56 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 8 1 56 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 8 0 56 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 8 1 56 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 8 0 59 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 8 1 59 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 8 0 59 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 8 1 59 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 8 0 61 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 8 1 61 0 62 0 (by decide)),by decide,by decide⟩

def code3232 : List Nat := [0x9d04c809003a019, 0xa404e826403a019, 0x15209d04c80a403a019, 0x19209d04c812403a019, 0x19a09d04c813403a019, 0x19e09d04c813c03a019, 0x9d04c81d003a019, 0xf404e826403a019, 0x9f04c809003e019, 0xa404f826403e019, 0x15e09f04c80bc03e019, 0x19209f04c812403e019, 0x19a09f04c813403e019, 0x19e09f04c813c03e019, 0x9f04c81d003e019, 0xf404f826403e019, 0xa904c80a4048019, 0xa90520264052019, 0xad04c80b4048019, 0xad052026405a019, 0xaf04c80bc048019, 0xaf052026405e019, 0xb504c80d4048019, 0xb704c80dc048019, 0xb7052026406e019, 0xbb04c80ec048019, 0xbb0520264076019, 0xc104c8104048019, 0xc10520264082019, 0xc904c8124048019, 0xc90520264092019, 0xcd04c8134048019]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3232 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3232+i.val) = code3232[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3232 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3232+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3232 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 11 0 13 0 16 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 11 0 13 0 16 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 11 0 13 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 11 0 13 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 11 0 13 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 11 0 13 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 11 0 13 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 11 0 13 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 11 0 14 0 16 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 11 0 14 0 16 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 11 0 14 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 11 0 14 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 11 0 14 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 11 0 14 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 11 0 14 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 11 0 14 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 11 0 16 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 11 0 16 1 19 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 11 0 16 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 11 0 16 1 21 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 11 0 16 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 11 0 16 1 22 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 11 0 16 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 11 0 16 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 11 0 16 1 26 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 11 0 16 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 11 0 16 1 28 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 11 0 16 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 11 0 16 1 31 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 11 0 16 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 11 0 16 1 35 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 11 0 16 0 37 0 (by decide)),by decide,by decide⟩

def code3264 : List Nat := [0xcd052026409a019, 0xcf04c813c048019, 0xcf052026409e019, 0xe104c8184048019, 0xe105202640c2019, 0xf104c81c4048019, 0xf105202640e2019, 0x7a0264048019, 0x5202640e8019, 0xf904c81e4048019, 0xf905202640f2019, 0xfd04c81f4048019, 0xfd05202640fa019, 0xff04c81fc048019, 0xff05202640fe019, 0x1920a904c8124052019, 0x19a0a904c8134052019, 0x19e0a904c813c052019, 0xf40548264052019, 0x16a0ad04c80d405a019, 0x1920ad04c812405a019, 0x19a0ad04c813405a019, 0x19e0ad04c813c05a019, 0xad04c81d005a019, 0xf4056826405a019, 0x1920af04c812405e019, 0x19a0af04c813405e019, 0x19e0af04c813c05e019, 0xaf04c81d005e019, 0xf4057826405e019, 0x1920b504c812406a019, 0x19a0b504c813406a019]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3264 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3264+i.val) = code3264[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3264 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3264+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3264 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 11 0 16 1 37 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 11 0 16 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 11 0 16 1 38 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 11 0 16 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 11 0 16 1 47 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 11 0 16 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 11 0 16 1 55 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 11 0 16 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 11 0 16 1 56 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 11 0 16 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 11 0 16 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 11 0 16 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 11 0 16 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 11 0 16 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 11 0 16 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 11 0 19 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 11 0 19 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 11 0 19 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 11 0 19 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 11 0 21 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 11 0 21 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 11 0 21 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 11 0 21 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 11 0 21 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 11 0 21 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 11 0 22 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 11 0 22 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 11 0 22 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 11 0 22 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 11 0 22 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 11 0 25 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 11 0 25 0 37 0 (by decide)),by decide,by decide⟩

def code3296 : List Nat := [0xf405a826406a019, 0x1920b704c812406e019, 0x19a0b704c813406e019, 0xf405b826406e019, 0x1920bb04c8124076019, 0x19a0bb04c8134076019, 0x19e0bb04c813c076019, 0xbb04c81d0076019, 0xf405d8264076019, 0x1920c104c8124082019, 0x19a0c104c8134082019, 0x19e0c104c813c082019, 0xc104c81d0082019, 0xf40608264082019, 0x19a0c904c8134092019, 0x19e0c904c813c092019, 0x1c20c904c8184092019, 0x1e20c904c81c4092019, 0xc904c81d0092019, 0xf40648264092019, 0x1f20c904c81e4092019, 0x1fa0c904c81f4092019, 0x1fe0c904c81fc092019, 0x19e0cd04c813c09a019, 0x1c20cd04c818409a019, 0x1e20cd04c81c409a019, 0xcd04c81d009a019, 0xf4066826409a019, 0x1f20cd04c81e409a019, 0x1fa0cd04c81f409a019, 0x1fe0cd04c81fc09a019, 0x1c20cf04c818409e019]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3296 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3296+i.val) = code3296[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3296 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3296+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3296 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 11 0 25 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 11 0 26 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 11 0 26 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 11 0 26 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 11 0 28 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 11 0 28 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 11 0 28 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 11 0 28 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 11 0 28 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 11 0 31 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 11 0 31 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 11 0 31 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 11 0 31 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 11 0 31 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 11 0 35 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 11 0 35 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 11 0 35 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 11 0 35 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 11 0 35 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 11 0 35 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 11 0 35 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 11 0 35 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 11 0 35 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 11 0 37 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 11 0 37 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 11 0 37 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 11 0 37 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 11 0 37 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 11 0 37 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 11 0 37 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 11 0 37 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 11 0 38 0 47 0 (by decide)),by decide,by decide⟩

def code3328 : List Nat := [0x1e20cf04c81c409e019, 0xcf04c81d009e019, 0xf4067826409e019, 0x1f20cf04c81e409e019, 0x1fa0cf04c81f409e019, 0x1fe0cf04c81fc09e019, 0xe104c81d00c2019, 0xf407082640c2019, 0x1fa0e104c81f40c2019, 0xf104c81d00e2019, 0xf407882640e2019, 0xf904c81e40e8019, 0xf907a02640f2019, 0xfd04c81f40e8019, 0xfd07a02640fa019, 0xff04c81fc0e8019, 0xff07a02640fe019, 0x9f04e809003e01d, 0xa404f827403e01d, 0x19209f04e812403e01d, 0x19a09f04e813403e01d, 0x19e09f04e813c03e01d, 0x9f04e81d003e01d, 0xf404f827403e01d, 0xa904e80a404801d, 0xa9052027405201d, 0xad04e80b404801d, 0xad052027405a01d, 0xaf04e80bc04801d, 0xaf052027405e01d, 0xb504e80d404801d, 0xb5052027406a01d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3328 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3328+i.val) = code3328[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3328 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3328+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3328 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 11 0 38 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 11 0 38 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 11 0 38 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 11 0 38 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 11 0 38 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 11 0 38 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 11 0 47 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 11 0 47 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 11 0 47 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 11 0 55 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 11 0 55 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 11 0 56 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 11 0 56 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 11 0 56 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 11 0 56 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 11 0 56 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 11 0 56 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 13 0 14 0 16 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 13 0 14 0 16 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 13 0 14 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 13 0 14 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 13 0 14 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 13 0 14 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 13 0 14 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 13 0 16 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 13 0 16 1 19 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 13 0 16 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 13 0 16 1 21 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 13 0 16 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 13 0 16 1 22 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 13 0 16 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 13 0 16 1 25 0 (by decide)),by decide,by decide⟩

def code3360 : List Nat := [0xb704e80dc04801d, 0xb7052027406e01d, 0xbb04e80ec04801d, 0xbb052027407601d, 0xc104e810404801d, 0xc1052027408201d, 0xc904e812404801d, 0xc9052027409201d, 0xcd04e813404801d, 0xcd052027409a01d, 0xcf04e813c04801d, 0xcf052027409e01d, 0xe104e818404801d, 0xe105202740c201d, 0xf104e81c404801d, 0xf105202740e201d, 0x7a027404801d, 0x5202740e801d, 0xf904e81e404801d, 0xf905202740f201d, 0xfd04e81f404801d, 0xfd05202740fa01d, 0xff04e81fc04801d, 0xff05202740fe01d, 0x1920a904e812405201d, 0x19a0a904e813405201d, 0x19e0a904e813c05201d, 0xa904e81d005201d, 0xf4054827405201d, 0x1920ad04e812405a01d, 0x19a0ad04e813405a01d, 0x19e0ad04e813c05a01d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3360 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3360+i.val) = code3360[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3360 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3360+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3360 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 13 0 16 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 13 0 16 1 26 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 13 0 16 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 13 0 16 1 28 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 13 0 16 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 13 0 16 1 31 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 13 0 16 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 13 0 16 1 35 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 13 0 16 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 13 0 16 1 37 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 13 0 16 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 13 0 16 1 38 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 13 0 16 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 13 0 16 1 47 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 13 0 16 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 13 0 16 1 55 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 13 0 16 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 13 0 16 1 56 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 13 0 16 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 13 0 16 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 13 0 16 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 13 0 16 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 13 0 16 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 13 0 16 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 13 0 19 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 13 0 19 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 13 0 19 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 13 0 19 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 13 0 19 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 13 0 21 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 13 0 21 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 13 0 21 0 38 0 (by decide)),by decide,by decide⟩

def code3392 : List Nat := [0xad04e81d005a01d, 0xf4056827405a01d, 0x1920af04e812405e01d, 0x19a0af04e813405e01d, 0x19e0af04e813c05e01d, 0xaf04e81d005e01d, 0xf4057827405e01d, 0x1920b504e812406a01d, 0x19a0b504e813406a01d, 0x19e0b504e813c06a01d, 0xb504e81d006a01d, 0xf405a827406a01d, 0x1fa0b504e81f406a01d, 0x1920b704e812406e01d, 0x19a0b704e813406e01d, 0x19e0b704e813c06e01d, 0xb704e81d006e01d, 0xf405b827406e01d, 0x1920bb04e812407601d, 0x19a0bb04e813407601d, 0x19e0bb04e813c07601d, 0xbb04e81d007601d, 0xf405d827407601d, 0x1920c104e812408201d, 0x19a0c104e813408201d, 0x19e0c104e813c08201d, 0xc104e81d008201d, 0xf4060827408201d, 0x1fe0c104e81fc08201d, 0x19a0c904e813409201d, 0x19e0c904e813c09201d, 0x1c20c904e818409201d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3392 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3392+i.val) = code3392[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3392 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3392+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3392 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 13 0 21 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 13 0 21 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 13 0 22 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 13 0 22 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 13 0 22 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 13 0 22 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 13 0 22 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 13 0 25 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 13 0 25 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 13 0 25 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 13 0 25 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 13 0 25 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 13 0 25 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 13 0 26 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 13 0 26 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 13 0 26 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 13 0 26 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 13 0 26 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 13 0 28 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 13 0 28 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 13 0 28 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 13 0 28 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 13 0 28 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 13 0 31 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 13 0 31 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 13 0 31 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 13 0 31 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 13 0 31 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 13 0 31 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 13 0 35 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 13 0 35 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 13 0 35 0 47 0 (by decide)),by decide,by decide⟩

def code3424 : List Nat := [0x1e20c904e81c409201d, 0xc904e81d009201d, 0xf4064827409201d, 0x1f20c904e81e409201d, 0x1fa0c904e81f409201d, 0x1fe0c904e81fc09201d, 0x19e0cd04e813c09a01d, 0x1c20cd04e818409a01d, 0x1e20cd04e81c409a01d, 0xcd04e81d009a01d, 0xf4066827409a01d, 0x1f20cd04e81e409a01d, 0x1fa0cd04e81f409a01d, 0x1fe0cd04e81fc09a01d, 0x1c20cf04e818409e01d, 0x1e20cf04e81c409e01d, 0xcf04e81d009e01d, 0xf4067827409e01d, 0x1f20cf04e81e409e01d, 0x1fa0cf04e81f409e01d, 0x1fe0cf04e81fc09e01d, 0x1e20e104e81c40c201d, 0xe104e81d00c201d, 0xf407082740c201d, 0xf104e81d00e201d, 0xf407882740e201d, 0xf904e81e40e801d, 0xf907a02740f201d, 0xfd04e81f40e801d, 0xfd07a02740fa01d, 0xff04e81fc0e801d, 0xff07a02740fe01d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3424 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3424+i.val) = code3424[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3424 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3424+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3424 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 13 0 35 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 13 0 35 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 13 0 35 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 13 0 35 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 13 0 35 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 13 0 35 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 13 0 37 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 13 0 37 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 13 0 37 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 13 0 37 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 13 0 37 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 13 0 37 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 13 0 37 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 13 0 37 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 13 0 38 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 13 0 38 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 13 0 38 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 13 0 38 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 13 0 38 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 13 0 38 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 13 0 38 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 13 0 47 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 13 0 47 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 13 0 47 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 13 0 55 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 13 0 55 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 13 0 56 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 13 0 56 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 13 0 56 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 13 0 56 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 13 0 56 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 13 0 56 1 62 0 (by decide)),by decide,by decide⟩

def code3456 : List Nat := [0x1fa0f904e81f40f201d, 0xa904f80a404801f, 0xa9052027c05201f, 0xad04f80b404801f, 0xad052027c05a01f, 0xaf04f80bc04801f, 0xaf052027c05e01f, 0xb504f80d404801f, 0xb5052027c06a01f, 0xb704f80dc04801f, 0xb7052027c06e01f, 0xbb04f80ec04801f, 0xbb052027c07601f, 0xc104f810404801f, 0xc1052027c08201f, 0xc904f812404801f, 0xc9052027c09201f, 0xcd04f813404801f, 0xcd052027c09a01f, 0xcf04f813c04801f, 0xcf052027c09e01f, 0xe104f818404801f, 0xe1052027c0c201f, 0xf104f81c404801f, 0xf1052027c0e201f, 0x7a027c04801f, 0x52027c0e801f, 0xf904f81e404801f, 0xf9052027c0f201f, 0xfd04f81f404801f, 0xfd052027c0fa01f, 0xff04f81fc04801f]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3456 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3456+i.val) = code3456[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3456 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3456+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3456 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 13 0 59 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 14 0 16 0 19 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 14 0 16 1 19 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 14 0 16 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 14 0 16 1 21 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 14 0 16 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 14 0 16 1 22 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 14 0 16 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 14 0 16 1 25 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 14 0 16 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 14 0 16 1 26 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 14 0 16 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 14 0 16 1 28 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 14 0 16 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 14 0 16 1 31 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 14 0 16 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 14 0 16 1 35 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 14 0 16 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 14 0 16 1 37 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 14 0 16 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 14 0 16 1 38 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 14 0 16 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 14 0 16 1 47 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 14 0 16 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 14 0 16 1 55 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 14 0 16 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 14 0 16 1 56 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 14 0 16 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 14 0 16 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 14 0 16 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 14 0 16 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 14 0 16 0 62 0 (by decide)),by decide,by decide⟩

def code3488 : List Nat := [0xff052027c0fe01f, 0x1920a904f812405201f, 0x19a0a904f813405201f, 0x19e0a904f813c05201f, 0xa904f81d005201f, 0xf4054827c05201f, 0x1920ad04f812405a01f, 0x19a0ad04f813405a01f, 0x19e0ad04f813c05a01f, 0xad04f81d005a01f, 0xf4056827c05a01f, 0x1920af04f812405e01f, 0x19a0af04f813405e01f, 0x19e0af04f813c05e01f, 0xaf04f81d005e01f, 0xf4057827c05e01f, 0x1820b504f810406a01f, 0x1920b504f812406a01f, 0x19a0b504f813406a01f, 0x19e0b504f813c06a01f, 0xb504f81d006a01f, 0xf405a827c06a01f, 0x1920b704f812406e01f, 0x19a0b704f813406e01f, 0x19e0b704f813c06e01f, 0xb704f81d006e01f, 0xf405b827c06e01f, 0x1920bb04f812407601f, 0x19a0bb04f813407601f, 0x19e0bb04f813c07601f, 0xbb04f81d007601f, 0xf405d827c07601f]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3488 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3488+i.val) = code3488[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3488 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3488+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3488 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 14 0 16 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 14 0 19 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 14 0 19 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 14 0 19 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 14 0 19 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 14 0 19 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 14 0 21 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 14 0 21 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 14 0 21 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 14 0 21 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 14 0 21 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 14 0 22 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 14 0 22 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 14 0 22 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 14 0 22 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 14 0 22 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 14 0 25 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 14 0 25 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 14 0 25 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 14 0 25 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 14 0 25 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 14 0 25 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 14 0 26 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 14 0 26 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 14 0 26 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 14 0 26 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 14 0 26 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 14 0 28 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 14 0 28 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 14 0 28 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 14 0 28 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 14 0 28 0 56 1 (by decide)),by decide,by decide⟩

def code3520 : List Nat := [0x1920c104f812408201f, 0x19a0c104f813408201f, 0x19e0c104f813c08201f, 0xc104f81d008201f, 0xf4060827c08201f, 0x19a0c904f813409201f, 0x19e0c904f813c09201f, 0x1c20c904f818409201f, 0x1e20c904f81c409201f, 0xc904f81d009201f, 0xf4064827c09201f, 0x1f20c904f81e409201f, 0x1fa0c904f81f409201f, 0x1fe0c904f81fc09201f, 0x19e0cd04f813c09a01f, 0x1c20cd04f818409a01f, 0x1e20cd04f81c409a01f, 0xcd04f81d009a01f, 0xf4066827c09a01f, 0x1f20cd04f81e409a01f, 0x1fa0cd04f81f409a01f, 0x1fe0cd04f81fc09a01f, 0x1c20cf04f818409e01f, 0x1e20cf04f81c409e01f, 0xcf04f81d009e01f, 0xf4067827c09e01f, 0x1f20cf04f81e409e01f, 0x1fa0cf04f81f409e01f, 0x1fe0cf04f81fc09e01f, 0xe104f81d00c201f, 0xf4070827c0c201f, 0xf104f81d00e201f]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3520 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3520+i.val) = code3520[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3520 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3520+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3520 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 14 0 31 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 14 0 31 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 14 0 31 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 14 0 31 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 14 0 31 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 14 0 35 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 14 0 35 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 14 0 35 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 14 0 35 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 14 0 35 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 14 0 35 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 14 0 35 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 14 0 35 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 14 0 35 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 14 0 37 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 14 0 37 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 14 0 37 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 14 0 37 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 14 0 37 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 14 0 37 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 14 0 37 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 14 0 37 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 14 0 38 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 14 0 38 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 14 0 38 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 14 0 38 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 14 0 38 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 14 0 38 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 14 0 38 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 14 0 47 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 14 0 47 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 14 0 55 0 56 0 (by decide)),by decide,by decide⟩

def code3552 : List Nat := [0xf4078827c0e201f, 0xf904f81e40e801f, 0xf907a027c0f201f, 0xfd04f81f40e801f, 0xfd07a027c0fa01f, 0xff04f81fc0e801f, 0xff07a027c0fe01f, 0xad05480b4052024, 0xad054829005a029, 0xaf05480bc052024, 0xaf054829005e029, 0xb505480d4052024, 0xb705480dc052024, 0xb7054829006e029, 0xbb05480ec052024, 0xbb0548290076029, 0xc10548104052024, 0xc10548290082029, 0xc90548124052024, 0xc90548290092029, 0xcd0548134052024, 0xcd054829009a029, 0xcf054813c052024, 0xcf054829009e029, 0xe10548184052024, 0xe105482900c2029, 0xf105481c4052024, 0xf105482900e2029, 0x7a02a4052024, 0x5482900e8029, 0xf905481e4052024, 0xf905482900f2029]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3552 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3552+i.val) = code3552[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3552 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3552+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3552 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 14 0 55 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 14 0 56 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 14 0 56 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 14 0 56 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 14 0 56 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 14 0 56 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 14 0 56 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 16 0 19 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 16 1 19 0 21 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 16 0 19 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 16 1 19 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 16 0 19 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 16 0 19 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 16 1 19 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 16 0 19 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 16 1 19 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 16 0 19 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 16 1 19 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 16 0 19 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 16 1 19 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 16 0 19 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 16 1 19 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 16 0 19 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 16 1 19 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 16 0 19 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 16 1 19 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 16 0 19 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 16 1 19 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 16 0 19 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 16 1 19 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 16 0 19 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 16 1 19 0 59 0 (by decide)),by decide,by decide⟩

def code3584 : List Nat := [0xfd05481f4052024, 0xfd05482900fa029, 0xff05481fc052024, 0xff05482900fe029, 0xaf05680bc05a024, 0xaf056829005e02d, 0xb505680d405a024, 0xb5056829006a02d, 0xb705680dc05a024, 0xb7056829006e02d, 0xbb05680ec05a024, 0xbb056829007602d, 0xc1056810405a024, 0xc1056829008202d, 0xc9056812405a024, 0xc9056829009202d, 0xcd056813405a024, 0xcd056829009a02d, 0xcf056813c05a024, 0xcf056829009e02d, 0xe1056818405a024, 0xe105682900c202d, 0xf105681c405a024, 0xf105682900e202d, 0x7a02b405a024, 0x5682900e802d, 0xf905681e405a024, 0xf905682900f202d, 0xfd05681f405a024, 0xfd05682900fa02d, 0xff05681fc05a024, 0xff05682900fe02d]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3584 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3584+i.val) = code3584[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3584 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3584+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3584 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 16 0 19 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 16 1 19 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 16 0 19 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 16 1 19 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 16 0 21 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 16 1 21 0 22 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 16 0 21 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 16 1 21 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 16 0 21 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 16 1 21 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 16 0 21 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 16 1 21 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 16 0 21 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 16 1 21 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 16 0 21 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 16 1 21 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 16 0 21 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 16 1 21 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 16 0 21 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 16 1 21 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 16 0 21 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 16 1 21 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 16 0 21 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 16 1 21 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 16 0 21 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 16 1 21 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 16 0 21 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 16 1 21 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 16 0 21 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 16 1 21 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 16 0 21 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 16 1 21 0 62 0 (by decide)),by decide,by decide⟩

def code3616 : List Nat := [0xb505780d405e024, 0xb5057829006a02f, 0xb705780dc05e024, 0xb7057829006e02f, 0xbb05780ec05e024, 0xbb057829007602f, 0xc1057810405e024, 0xc1057829008202f, 0xc9057812405e024, 0xc9057829009202f, 0xcd057813405e024, 0xcd057829009a02f, 0xcf057813c05e024, 0xcf057829009e02f, 0xe1057818405e024, 0xe105782900c202f, 0xf105781c405e024, 0xf105782900e202f, 0x7a02bc05e024, 0x5782900e802f, 0xf905781e405e024, 0xf905782900f202f, 0xfd05781f405e024, 0xfd05782900fa02f, 0xff05781fc05e024, 0xff05782900fe02f, 0xb705a80dc06a024, 0xbb05a80ec06a024, 0xbb05a8290076035, 0xc105a810406a024, 0xc105a8290082035, 0xc905a812406a024]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3616 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3616+i.val) = code3616[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3616 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3616+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3616 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 16 0 22 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 16 1 22 0 25 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 16 0 22 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 16 1 22 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 16 0 22 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 16 1 22 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 16 0 22 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 16 1 22 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 16 0 22 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 16 1 22 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 16 0 22 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 16 1 22 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 16 0 22 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 16 1 22 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 16 0 22 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 16 1 22 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 16 0 22 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 16 1 22 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 16 0 22 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 16 1 22 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 16 0 22 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 16 1 22 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 16 0 22 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 16 1 22 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 16 0 22 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 16 1 22 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 16 0 25 0 26 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 16 0 25 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 16 1 25 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 16 0 25 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 16 1 25 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 16 0 25 0 35 0 (by decide)),by decide,by decide⟩

def code3648 : List Nat := [0xc905a8290092035, 0xcd05a813406a024, 0xcd05a829009a035, 0xcf05a813c06a024, 0xcf05a829009e035, 0xe105a818406a024, 0xe105a82900c2035, 0xf105a81c406a024, 0xf105a82900e2035, 0x7a02d406a024, 0x5a82900e8035, 0xf905a81e406a024, 0xf905a82900f2035, 0xfd05a81f406a024, 0xfd05a82900fa035, 0xff05a81fc06a024, 0xff05a82900fe035, 0xbb05b80ec06e024, 0xbb05b8290076037, 0xc105b810406e024, 0xc105b8290082037, 0xc905b812406e024, 0xc905b8290092037, 0xcd05b813406e024, 0xcd05b829009a037, 0xcf05b813c06e024, 0xcf05b829009e037, 0xe105b818406e024, 0xe105b82900c2037, 0xf105b81c406e024, 0xf105b82900e2037, 0x7a02dc06e024]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3648 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3648+i.val) = code3648[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3648 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3648+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3648 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 16 1 25 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 16 0 25 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 16 1 25 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 16 0 25 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 16 1 25 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 16 0 25 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 16 1 25 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 16 0 25 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 16 1 25 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 16 0 25 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 16 1 25 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 16 0 25 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 16 1 25 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 16 0 25 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 16 1 25 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 16 0 25 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 16 1 25 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 16 0 26 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 16 1 26 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 16 0 26 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 16 1 26 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 16 0 26 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 16 1 26 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 16 0 26 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 16 1 26 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 16 0 26 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 16 1 26 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 16 0 26 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 16 1 26 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 16 0 26 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 16 1 26 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 16 0 26 0 56 1 (by decide)),by decide,by decide⟩

def code3680 : List Nat := [0x5b82900e8037, 0xf905b81e406e024, 0xf905b82900f2037, 0xfd05b81f406e024, 0xfd05b82900fa037, 0xff05b81fc06e024, 0xff05b82900fe037, 0xc105d8104076024, 0xc105d829008203b, 0xc905d8124076024, 0xc905d829009203b, 0xcd05d8134076024, 0xcd05d829009a03b, 0xcf05d813c076024, 0xcf05d829009e03b, 0xe105d8184076024, 0xe105d82900c203b, 0xf105d81c4076024, 0xf105d82900e203b, 0x7a02ec076024, 0x5d82900e803b, 0xf905d81e4076024, 0xf905d82900f203b, 0xfd05d81f4076024, 0xfd05d82900fa03b, 0xff05d81fc076024, 0xff05d82900fe03b, 0xc90608124082024, 0xc90608290092041, 0xcd0608134082024, 0xcd060829009a041, 0xcf060813c082024]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3680 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3680+i.val) = code3680[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3680 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3680+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3680 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 16 1 26 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 16 0 26 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 16 1 26 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 16 0 26 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 16 1 26 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 16 0 26 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 16 1 26 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 16 0 28 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 16 1 28 0 31 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 16 0 28 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 16 1 28 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 16 0 28 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 16 1 28 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 16 0 28 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 16 1 28 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 16 0 28 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 16 1 28 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 16 0 28 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 16 1 28 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 16 0 28 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 16 1 28 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 16 0 28 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 16 1 28 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 16 0 28 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 16 1 28 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 16 0 28 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 16 1 28 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 16 0 31 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 16 1 31 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 16 0 31 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 16 1 31 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 16 0 31 0 38 0 (by decide)),by decide,by decide⟩

def code3712 : List Nat := [0xcf060829009e041, 0xe10608184082024, 0xe106082900c2041, 0xf106081c4082024, 0xf106082900e2041, 0x7a0304082024, 0x6082900e8041, 0xf906081e4082024, 0xf906082900f2041, 0xfd06081f4082024, 0xfd06082900fa041, 0xff06081fc082024, 0xff06082900fe041, 0xcd0648134092024, 0xcd064829009a049, 0xcf064813c092024, 0xcf064829009e049, 0xe10648184092024, 0xe106482900c2049, 0xf106481c4092024, 0xf106482900e2049, 0x7a0324092024, 0x6482900e8049, 0xf906481e4092024, 0xf906482900f2049, 0xfd06481f4092024, 0xfd06482900fa049, 0xff06481fc092024, 0xff06482900fe049, 0xcf066813c09a024, 0xcf066829009e04d, 0xe1066818409a024]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3712 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3712+i.val) = code3712[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3712 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3712+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3712 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 16 1 31 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 16 0 31 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 16 1 31 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 16 0 31 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 16 1 31 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 16 0 31 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 16 1 31 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 16 0 31 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 16 1 31 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 16 0 31 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 16 1 31 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 16 0 31 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 16 1 31 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 16 0 35 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 16 1 35 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 16 0 35 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 16 1 35 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 16 0 35 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 16 1 35 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 16 0 35 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 16 1 35 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 16 0 35 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 16 1 35 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 16 0 35 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 16 1 35 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 16 0 35 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 16 1 35 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 16 0 35 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 16 1 35 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 16 0 37 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 16 1 37 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 16 0 37 0 47 0 (by decide)),by decide,by decide⟩

def code3744 : List Nat := [0xe106682900c204d, 0xf106681c409a024, 0xf106682900e204d, 0x7a033409a024, 0x6682900e804d, 0xf906681e409a024, 0xf906682900f204d, 0xfd06681f409a024, 0xfd06682900fa04d, 0xff06681fc09a024, 0xff06682900fe04d, 0xe1067818409e024, 0xe106782900c204f, 0xf106781c409e024, 0xf106782900e204f, 0x7a033c09e024, 0x6782900e804f, 0xf906781e409e024, 0xf906782900f204f, 0xfd06781f409e024, 0xfd06782900fa04f, 0xff06781fc09e024, 0xff06782900fe04f, 0xf107081c40c2024, 0xf107082900e2061, 0x7a03840c2024, 0x7082900e8061, 0xf907081e40c2024, 0xf907082900f2061, 0xfd07081f40c2024, 0xfd07082900fa061, 0xff07081fc0c2024]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3744 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3744+i.val) = code3744[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3744 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3744+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3744 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 16 1 37 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 16 0 37 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 16 1 37 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 16 0 37 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 16 1 37 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 16 0 37 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 16 1 37 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 16 0 37 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 16 1 37 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 16 0 37 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 16 1 37 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 16 0 38 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 16 1 38 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 16 0 38 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 16 1 38 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 16 0 38 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 16 1 38 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 16 0 38 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 16 1 38 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 16 0 38 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 16 1 38 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 16 0 38 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 16 1 38 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 16 0 47 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 16 1 47 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 16 0 47 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 16 1 47 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 16 0 47 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 16 1 47 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 16 0 47 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 16 1 47 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 16 0 47 0 62 0 (by decide)),by decide,by decide⟩

def code3776 : List Nat := [0xff07082900fe061, 0x7a03c40e2024, 0x7882900e8071, 0xf907881e40e2024, 0xf907882900f2071, 0xfd07881f40e2024, 0xfd07882900fa071, 0xff07881fc0e2024, 0xff07882900fe071, 0x7c83d00f2024, 0x7c82900f2074, 0x7e83d00fa024, 0x7e82900fa074, 0x7f83d00fe024, 0x7f82900fe074, 0xfd07c81f40f2024, 0xfd07c82900fa079, 0xff07c81fc0f2024, 0xff07c82900fe079, 0xff07e81fc0fa024, 0xff07e82900fe07d, 0x1920ad054812405a029, 0x19a0ad054813405a029, 0x19e0ad054813c05a029, 0xad05481d005a029, 0xf405682a405a029, 0x1920af054812405e029, 0x19a0af054813405e029, 0x19e0af054813c05e029, 0xaf05481d005e029, 0xf405782a405e029, 0x1920b5054812406a029]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3776 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3776+i.val) = code3776[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3776 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3776+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3776 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 16 1 47 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 16 0 55 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 16 1 55 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 16 0 55 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 16 1 55 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 16 0 55 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 16 1 55 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 16 0 55 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 16 1 55 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 16 0 56 1 59 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 16 1 56 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 16 0 56 1 61 0 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 16 1 56 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 16 0 56 1 62 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 16 1 56 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 16 0 59 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 16 1 59 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 16 0 59 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 16 1 59 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 16 0 61 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 16 1 61 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 19 0 21 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 19 0 21 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 19 0 21 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 19 0 21 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 19 0 21 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 19 0 22 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 19 0 22 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 19 0 22 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 19 0 22 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 19 0 22 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 19 0 25 0 35 0 (by decide)),by decide,by decide⟩

def code3808 : List Nat := [0x19a0b5054813406a029, 0xf405a82a406a029, 0x1760b705480ec06e029, 0x1920b7054812406e029, 0x19a0b7054813406e029, 0x19e0b7054813c06e029, 0xf405b82a406e029, 0x1920bb0548124076029, 0x19a0bb0548134076029, 0x19e0bb054813c076029, 0xbb05481d0076029, 0xf405d82a4076029, 0x1920c10548124082029, 0x19a0c10548134082029, 0x19e0c1054813c082029, 0xc105481d0082029, 0xf406082a4082029, 0x19a0c90548134092029, 0x19e0c9054813c092029, 0x1c20c90548184092029, 0x1e20c905481c4092029, 0xc905481d0092029, 0xf406482a4092029, 0x1f20c905481e4092029, 0x1fa0c905481f4092029, 0x1fe0c905481fc092029, 0x19e0cd054813c09a029, 0x1c20cd054818409a029, 0x1e20cd05481c409a029, 0xcd05481d009a029, 0xf406682a409a029, 0x1f20cd05481e409a029]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem eq3808 : ∀ i : Fin 32, (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3808+i.val) = code3808[i.val]?.getD 0 := by
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1]
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem valid3808 {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (i : Fin 32) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) (3808+i.val))
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  dsimp only [m]
  rw [eq3808 i]
  have hcases : i.val=0 ∨ i.val=1 ∨ i.val=2 ∨ i.val=3 ∨ i.val=4 ∨ i.val=5 ∨ i.val=6 ∨ i.val=7 ∨ i.val=8 ∨ i.val=9 ∨ i.val=10 ∨ i.val=11 ∨ i.val=12 ∨ i.val=13 ∨ i.val=14 ∨ i.val=15 ∨ i.val=16 ∨ i.val=17 ∨ i.val=18 ∨ i.val=19 ∨ i.val=20 ∨ i.val=21 ∨ i.val=22 ∨ i.val=23 ∨ i.val=24 ∨ i.val=25 ∨ i.val=26 ∨ i.val=27 ∨ i.val=28 ∨ i.val=29 ∨ i.val=30 ∨ i.val=31 := by omega
  rcases hcases with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9|h10|h11|h12|h13|h14|h15|h16|h17|h18|h19|h20|h21|h22|h23|h24|h25|h26|h27|h28|h29|h30|h31
  · rw [h0]
    exact ⟨(three h 19 0 25 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h1]
    exact ⟨(three h 19 0 25 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h2]
    exact ⟨(three h 19 0 26 0 28 0 (by decide)),by decide,by decide⟩
  · rw [h3]
    exact ⟨(three h 19 0 26 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h4]
    exact ⟨(three h 19 0 26 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h5]
    exact ⟨(three h 19 0 26 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h6]
    exact ⟨(three h 19 0 26 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h7]
    exact ⟨(three h 19 0 28 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h8]
    exact ⟨(three h 19 0 28 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h9]
    exact ⟨(three h 19 0 28 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h10]
    exact ⟨(three h 19 0 28 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h11]
    exact ⟨(three h 19 0 28 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h12]
    exact ⟨(three h 19 0 31 0 35 0 (by decide)),by decide,by decide⟩
  · rw [h13]
    exact ⟨(three h 19 0 31 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h14]
    exact ⟨(three h 19 0 31 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h15]
    exact ⟨(three h 19 0 31 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h16]
    exact ⟨(three h 19 0 31 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h17]
    exact ⟨(three h 19 0 35 0 37 0 (by decide)),by decide,by decide⟩
  · rw [h18]
    exact ⟨(three h 19 0 35 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h19]
    exact ⟨(three h 19 0 35 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h20]
    exact ⟨(three h 19 0 35 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h21]
    exact ⟨(three h 19 0 35 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h22]
    exact ⟨(three h 19 0 35 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h23]
    exact ⟨(three h 19 0 35 0 59 0 (by decide)),by decide,by decide⟩
  · rw [h24]
    exact ⟨(three h 19 0 35 0 61 0 (by decide)),by decide,by decide⟩
  · rw [h25]
    exact ⟨(three h 19 0 35 0 62 0 (by decide)),by decide,by decide⟩
  · rw [h26]
    exact ⟨(three h 19 0 37 0 38 0 (by decide)),by decide,by decide⟩
  · rw [h27]
    exact ⟨(three h 19 0 37 0 47 0 (by decide)),by decide,by decide⟩
  · rw [h28]
    exact ⟨(three h 19 0 37 0 55 0 (by decide)),by decide,by decide⟩
  · rw [h29]
    exact ⟨(three h 19 0 37 0 56 0 (by decide)),by decide,by decide⟩
  · rw [h30]
    exact ⟨(three h 19 0 37 0 56 1 (by decide)),by decide,by decide⟩
  · rw [h31]
    exact ⟨(three h 19 0 37 0 59 0 (by decide)),by decide,by decide⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem range {p : Path} {d t} (h : Physical d t p) (ori : oriented p) (sub : [0,40,48,33] ⊆ d) (fit : Wedge.KFifth.Fits [0,40,48,33] [34] d) (j : Nat) (hl : 2560 ≤ j) (hh : j < 3840) :
  let dec := fun w : Nat => (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
  let m := dec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j)
  CertK.Valid (total t p d) m ∧ m.testBit 0 = false ∧ m.testBit 1 = false := by
  intro dec m
  by_cases he0_20 : j < 3200
  · by_cases he0_10 : j < 2880
    · by_cases he0_5 : j < 2720
      · by_cases he0_2 : j < 2624
        · by_cases he0_1 : j < 2592
          · have v := valid2560 h ori sub fit ⟨j-2560,by omega⟩
            rw [show 2560+(j-2560)=j by omega] at v
            exact v
          · have v := valid2592 h ori sub fit ⟨j-2592,by omega⟩
            rw [show 2592+(j-2592)=j by omega] at v
            exact v
        · by_cases he2_3 : j < 2656
          · have v := valid2624 h ori sub fit ⟨j-2624,by omega⟩
            rw [show 2624+(j-2624)=j by omega] at v
            exact v
          · by_cases he3_4 : j < 2688
            · have v := valid2656 h ori sub fit ⟨j-2656,by omega⟩
              rw [show 2656+(j-2656)=j by omega] at v
              exact v
            · have v := valid2688 h ori sub fit ⟨j-2688,by omega⟩
              rw [show 2688+(j-2688)=j by omega] at v
              exact v
      · by_cases he5_7 : j < 2784
        · by_cases he5_6 : j < 2752
          · have v := valid2720 h ori sub fit ⟨j-2720,by omega⟩
            rw [show 2720+(j-2720)=j by omega] at v
            exact v
          · have v := valid2752 h ori sub fit ⟨j-2752,by omega⟩
            rw [show 2752+(j-2752)=j by omega] at v
            exact v
        · by_cases he7_8 : j < 2816
          · have v := valid2784 h ori sub fit ⟨j-2784,by omega⟩
            rw [show 2784+(j-2784)=j by omega] at v
            exact v
          · by_cases he8_9 : j < 2848
            · have v := valid2816 h ori sub fit ⟨j-2816,by omega⟩
              rw [show 2816+(j-2816)=j by omega] at v
              exact v
            · have v := valid2848 h ori sub fit ⟨j-2848,by omega⟩
              rw [show 2848+(j-2848)=j by omega] at v
              exact v
    · by_cases he10_15 : j < 3040
      · by_cases he10_12 : j < 2944
        · by_cases he10_11 : j < 2912
          · have v := valid2880 h ori sub fit ⟨j-2880,by omega⟩
            rw [show 2880+(j-2880)=j by omega] at v
            exact v
          · have v := valid2912 h ori sub fit ⟨j-2912,by omega⟩
            rw [show 2912+(j-2912)=j by omega] at v
            exact v
        · by_cases he12_13 : j < 2976
          · have v := valid2944 h ori sub fit ⟨j-2944,by omega⟩
            rw [show 2944+(j-2944)=j by omega] at v
            exact v
          · by_cases he13_14 : j < 3008
            · have v := valid2976 h ori sub fit ⟨j-2976,by omega⟩
              rw [show 2976+(j-2976)=j by omega] at v
              exact v
            · have v := valid3008 h ori sub fit ⟨j-3008,by omega⟩
              rw [show 3008+(j-3008)=j by omega] at v
              exact v
      · by_cases he15_17 : j < 3104
        · by_cases he15_16 : j < 3072
          · have v := valid3040 h ori sub fit ⟨j-3040,by omega⟩
            rw [show 3040+(j-3040)=j by omega] at v
            exact v
          · have v := valid3072 h ori sub fit ⟨j-3072,by omega⟩
            rw [show 3072+(j-3072)=j by omega] at v
            exact v
        · by_cases he17_18 : j < 3136
          · have v := valid3104 h ori sub fit ⟨j-3104,by omega⟩
            rw [show 3104+(j-3104)=j by omega] at v
            exact v
          · by_cases he18_19 : j < 3168
            · have v := valid3136 h ori sub fit ⟨j-3136,by omega⟩
              rw [show 3136+(j-3136)=j by omega] at v
              exact v
            · have v := valid3168 h ori sub fit ⟨j-3168,by omega⟩
              rw [show 3168+(j-3168)=j by omega] at v
              exact v
  · by_cases he20_30 : j < 3520
    · by_cases he20_25 : j < 3360
      · by_cases he20_22 : j < 3264
        · by_cases he20_21 : j < 3232
          · have v := valid3200 h ori sub fit ⟨j-3200,by omega⟩
            rw [show 3200+(j-3200)=j by omega] at v
            exact v
          · have v := valid3232 h ori sub fit ⟨j-3232,by omega⟩
            rw [show 3232+(j-3232)=j by omega] at v
            exact v
        · by_cases he22_23 : j < 3296
          · have v := valid3264 h ori sub fit ⟨j-3264,by omega⟩
            rw [show 3264+(j-3264)=j by omega] at v
            exact v
          · by_cases he23_24 : j < 3328
            · have v := valid3296 h ori sub fit ⟨j-3296,by omega⟩
              rw [show 3296+(j-3296)=j by omega] at v
              exact v
            · have v := valid3328 h ori sub fit ⟨j-3328,by omega⟩
              rw [show 3328+(j-3328)=j by omega] at v
              exact v
      · by_cases he25_27 : j < 3424
        · by_cases he25_26 : j < 3392
          · have v := valid3360 h ori sub fit ⟨j-3360,by omega⟩
            rw [show 3360+(j-3360)=j by omega] at v
            exact v
          · have v := valid3392 h ori sub fit ⟨j-3392,by omega⟩
            rw [show 3392+(j-3392)=j by omega] at v
            exact v
        · by_cases he27_28 : j < 3456
          · have v := valid3424 h ori sub fit ⟨j-3424,by omega⟩
            rw [show 3424+(j-3424)=j by omega] at v
            exact v
          · by_cases he28_29 : j < 3488
            · have v := valid3456 h ori sub fit ⟨j-3456,by omega⟩
              rw [show 3456+(j-3456)=j by omega] at v
              exact v
            · have v := valid3488 h ori sub fit ⟨j-3488,by omega⟩
              rw [show 3488+(j-3488)=j by omega] at v
              exact v
    · by_cases he30_35 : j < 3680
      · by_cases he30_32 : j < 3584
        · by_cases he30_31 : j < 3552
          · have v := valid3520 h ori sub fit ⟨j-3520,by omega⟩
            rw [show 3520+(j-3520)=j by omega] at v
            exact v
          · have v := valid3552 h ori sub fit ⟨j-3552,by omega⟩
            rw [show 3552+(j-3552)=j by omega] at v
            exact v
        · by_cases he32_33 : j < 3616
          · have v := valid3584 h ori sub fit ⟨j-3584,by omega⟩
            rw [show 3584+(j-3584)=j by omega] at v
            exact v
          · by_cases he33_34 : j < 3648
            · have v := valid3616 h ori sub fit ⟨j-3616,by omega⟩
              rw [show 3616+(j-3616)=j by omega] at v
              exact v
            · have v := valid3648 h ori sub fit ⟨j-3648,by omega⟩
              rw [show 3648+(j-3648)=j by omega] at v
              exact v
      · by_cases he35_37 : j < 3744
        · by_cases he35_36 : j < 3712
          · have v := valid3680 h ori sub fit ⟨j-3680,by omega⟩
            rw [show 3680+(j-3680)=j by omega] at v
            exact v
          · have v := valid3712 h ori sub fit ⟨j-3712,by omega⟩
            rw [show 3712+(j-3712)=j by omega] at v
            exact v
        · by_cases he37_38 : j < 3776
          · have v := valid3744 h ori sub fit ⟨j-3744,by omega⟩
            rw [show 3744+(j-3744)=j by omega] at v
            exact v
          · by_cases he38_39 : j < 3808
            · have v := valid3776 h ori sub fit ⟨j-3776,by omega⟩
              rw [show 3776+(j-3776)=j by omega] at v
              exact v
            · have v := valid3808 h ori sub fit ⟨j-3808,by omega⟩
              rw [show 3808+(j-3808)=j by omega] at v
              exact v
end P40331RootRange

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H1_R1.H3 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H1_R1.H3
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
